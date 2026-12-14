import Percolator.Verify.TypedVaultLpOracleAmmFixture
import Percolator.Verify.TypedVaultLpOracleAmmFront

/-!
O(1)-lookup fast evaluator `fastTradeWithMatcher` and soundness equivalence theorems proving it
matches real compiled `handleTradeWithMatcher` + Agave-marshaling `oracleAmmCpiHandler` on the
concrete `OracleAmm` witness fixture (Issues #131, #150, Astra 6.3 P0 fix).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmFast

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAmmMatcher Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedVaultLpOracleAmmHandler Percolator.Verify.TypedVaultLpWitnessFixture
open Percolator.Verify.TypedVaultLpOracleAmmFixture

/-- Shared callee `SvmState` built from pre-resolved `ammResolved` / `ammSpecs`. -/
def ammCalleeState (mem : Ptr → UInt8) (inv : CpiInvocation) : SvmState :=
  let calMem := fastCalleeMem sampleMatcherProgId mem inv.dataPtr inv.dataLen
    (ammResolved.zip ammSpecs) ammSpecs.length (totalAccsBytes ammSpecs) inv.dataLen.toNat
  { mem := calMem, stackSp := STACK_MEM_HI,
    callerProgramId := pubkeyToBytes sampleMatcherProgId,
    txDataAllocated := inv.txDataAllocated, cpiHandler := defaultCpiHandler,
    cpiBaselineMem := some calMem, cpiBaselineSlots := cpiBaselineSlotsOf ammSpecs,
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      let idxs := List.range ammSpecs.length
      (idxs.find? fun i => p == accPtr ACC_MEM_LO ammSpecs i + ABI.accLamportsOffset).bind
        fun i => match ammSpecs[i]? with
          | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
          | none => none }

/-- O(1)-lookup evaluator for `oracleAmmCpiHandler` when CPI resolution matches the witness fixture. -/
def fastOracleAmmCall (mem : Ptr → UInt8) (inv : CpiInvocation) : Option (Ptr → UInt8) :=
  if !(isProgInvBool sampleMatcherProgId mem inv && cpiCalleeMarshalBoundsBool mem inv) then none
  else
    match resolveCpiInfos mem inv with
    | none => none
    | some res =>
      if !(cpiInfoListEq res ammResolved && (cpiCalleeAccSpecs mem inv == ammSpecs) &&
          (cpiCalleeAccSpecsOf mem inv ammResolved == ammSpecs) && cpiInfoListEq inv.infos ammResolved &&
          cpiMetaAllowsWrite mem inv ammInfo0 && !cpiMetaAllowsWrite mem inv ammInfo1 &&
          !cpiMetaAllowsWrite mem inv ammInfo2 && memEq32 mem ammInfo0.ownerPtr inv.progKeyPtr &&
          !memEq32 mem ammInfo1.ownerPtr inv.progKeyPtr &&
          !memEq32 mem ammInfo2.ownerPtr inv.progKeyPtr) then none
      else
        match handleOracleAmmQuote ACC_MEM_LO
            { ammCalleeState mem inv with slot := 10, unixTimestamp := 1000 } with
        | .err _ _ => none
        | .ok () tQuote =>
          if !(tQuote.readU64 (accPtr ACC_MEM_LO ammSpecs 0 + ABI.accLamportsOffset) == 1000000) then none
          else
            some fun x =>
              if decide (inSpanNat ammInfo0.dataPtr
                  (ammInfo0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) then
                fastCommitOneAccount 1000000 tQuote.mem (accPtr ACC_MEM_LO ammSpecs 0) ammInfo0 mem x
              else mem x

private theorem of_not_neg {b : Bool} (h : ¬ ((!b) = true)) : b = true := by
  cases b with
  | true => rfl
  | false => exact absurd rfl h

private theorem of_neg_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | true => cases h
  | false => rfl

private theorem commitCpiCalleeWritableGo_3 (origMem : Ptr → UInt8) (inv : CpiInvocation)
    (allSpecs : List SerializedAccSpec) (cs' : SvmState)
    (i0 i1 i2 : CpiAccountInfo) (s0 s1 s2 : SerializedAccSpec) (curMem : Ptr → UInt8)
    (hd0 : s0.isDup = false) (hd1 : s1.isDup = false) (hd2 : s2.isDup = false) :
    commitCpiCalleeWritableGo origMem inv allSpecs cs' 0 [i0, i1, i2] [s0, s1, s2] curMem =
      commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs 2) i2
        (commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs 1) i1
          (commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs 0) i0 curMem)) := by
  unfold commitCpiCalleeWritableGo
  rw [hd0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold commitCpiCalleeWritableGo
  rw [hd1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold commitCpiCalleeWritableGo
  rw [hd2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

theorem fastOracleAmmCall_eq {mem : Ptr → UInt8} {inv : CpiInvocation} {propMem : Ptr → UInt8}
    (h : fastOracleAmmCall mem inv = some propMem) :
    oracleAmmCpiHandler sampleMatcherProgId 10 1000 mem inv = (0, propMem) := by
  unfold fastOracleAmmCall at h
  split at h
  · cases h
  · rename_i hTgtBnd
    have hTB := Bool.and_eq_true _ _ |>.mp (of_not_neg hTgtBnd)
    obtain ⟨hTgt, hBnd⟩ := hTB
    cases hRes : resolveCpiInfos mem inv with
    | none =>
      rw [hRes] at h
      cases h
    | some res =>
      rw [hRes] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hAll
        have hAll' := of_not_neg hAll
        simp only [Bool.and_eq_true, beq_iff_eq] at hAll'
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hResEq, hSp⟩, hSpOf⟩, hInfEq⟩, hW0⟩, hW1⟩, hW2⟩, hO0⟩, hO1⟩, hO2⟩ := hAll'
        have hW1' := of_neg_true hW1
        have hW2' := of_neg_true hW2
        have hO1' := of_neg_true hO1
        have hO2' := of_neg_true hO2
        have hResA : resolveCpiInfos mem inv = some ammResolved := by
          rw [hRes, cpiInfoListEq_eq hResEq]
        have hCalMem := marshalCpiCalleeMem_eq_fast sampleMatcherProgId mem inv ammResolved ammSpecs
          hResA hSp
        have hM : marshalCpiCalleeState sampleMatcherProgId mem inv = some (ammCalleeState mem inv) := by
          unfold marshalCpiCalleeState marshalCpiCalleeStateWith ammCalleeState
          rw [hBnd, hCalMem, hSp]
          rfl
        cases hQ : handleOracleAmmQuote ACC_MEM_LO
            { ammCalleeState mem inv with slot := 10, unixTimestamp := 1000 } with
        | err _ _ =>
          rw [hQ] at h
          cases h
        | ok u tQuote =>
          cases u
          rw [hQ] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i hLam
            have hLam' : tQuote.readU64 (accPtr ACC_MEM_LO ammSpecs 0 + ABI.accLamportsOffset) = 1000000 :=
              beq_iff_eq.mp (of_not_neg hLam)
            have hPropEq := Option.some.inj h
            unfold oracleAmmCpiHandler
            rw [hTgt]
            simp only [↓reduceIte, hM]
            rw [hQ]
            dsimp only
            refine Prod.ext rfl ?_
            rw [← hPropEq]
            funext x
            have hAllow : oracleAmmWriteAllowed mem inv x =
                decide (inSpanNat ammInfo0.dataPtr
                  (ammInfo0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) := by
              unfold oracleAmmWriteAllowed
              rw [cpiInfoListEq_eq hInfEq]
              unfold ammResolved
              simp only [List.any_cons, List.any_nil, hW0, hW1', hW2', hO0, hO1', hO2',
                Bool.true_and, Bool.false_and, Bool.or_false]
            have hCommit : commitCpiCalleeWritable mem inv tQuote =
                fastCommitOneAccount 1000000 tQuote.mem (accPtr ACC_MEM_LO ammSpecs 0) ammInfo0 mem := by
              unfold commitCpiCalleeWritable
              rw [hResA]
              dsimp only
              rw [hSpOf]
              have h3 := commitCpiCalleeWritableGo_3 mem inv ammSpecs tQuote
                ammInfo0 ammInfo1 ammInfo2 ammSpecs[0] ammSpecs[1] ammSpecs[2] mem rfl rfl rfl
              have hEq3 : commitCpiCalleeWritableGo mem inv ammSpecs tQuote 0 ammResolved ammSpecs mem =
                  commitCpiCalleeWritableGo mem inv ammSpecs tQuote 0
                    [ammInfo0, ammInfo1, ammInfo2] [ammSpecs[0], ammSpecs[1], ammSpecs[2]] mem := rfl
              rw [hEq3, h3,
                commitOneCpiAccount_noop _ _ _ _ _ _ hW2',
                commitOneCpiAccount_noop _ _ _ _ _ _ hW1',
                commitOneCpiAccount_eq_fast _ _ _ _ _ _ 1000000 hW0 hLam']
            dsimp only
            rw [hAllow, hCommit]

/-- Fast equivalent of `sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0` for `oracleAmmCpiHandler`. -/
def fastInvokeOracleAmm (f : MatcherFront) : SolanaM UInt64 := fun s =>
  if f.wire.1 == 0 || (f.wire.2.2 != 0 && f.wire.2.1 == 0) || f.wire.2.2 > 255 then .err 1 s
  else
    let inv := decodeCpiInvocation s.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    if !cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid inv then .err 1 s
    else if s.cpiBaselineMem.isSome &&
        !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
          s.cpiBaselineSlots then .err 1 s
    else
      match fastOracleAmmCall s.mem inv with
      | none => .err 1 s
      | some proposedMem =>
        if cpiModeOf s inv == .committed && !cpiCommittedWritebackOk s.mem proposedMem inv then .err 1 s
        else
          let growth := cpiTotalDataIncrease s.mem proposedMem inv inv.infos
          let newTxAlloc := s.txDataAllocated + growth
          if !cpiDataLensValid s.mem proposedMem inv inv.infos then .err 1 s
          else if newTxAlloc < s.txDataAllocated || newTxAlloc > MAX_TX_DATA_ALLOC then .err 1 s
          else
            match inv.infos.filterMap (cpiWriteWindowOf s.mem proposedMem inv · (cpiModeOf s inv)) with
            | [w] =>
              if !cpiWinEq w ammWin0 then .err 1 s
              else
                let (nextRetData, nextRetProgId) :=
                  match s.cpiReturnDataHandler s.mem inv with
                  | none => ([], [])
                  | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)
                let newMem := fun a => if ammWin0.contains a then proposedMem a else s.mem a
                .ok 0 { s with
                  mem := newMem, txDataAllocated := newTxAlloc,
                  returnData := nextRetData, returnDataProgramId := nextRetProgId,
                  cpiBaselineMem := if s.cpiBaselineMem.isSome then some newMem else s.cpiBaselineMem,
                  cpiTrace := s.cpiTrace ++ [inv] }
            | _ => .err 1 s

theorem fastInvokeOracleAmm_eq {f : MatcherFront} {s sC : SvmState}
    (hCpi : s.cpiHandler = oracleAmmCpiHandler sampleMatcherProgId 10 1000)
    (hFast : fastInvokeOracleAmm f s = .ok 0 sC) :
    sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 s = .ok 0 sC := by
  cases s
  dsimp only at hCpi
  subst hCpi
  unfold fastInvokeOracleAmm at hFast
  unfold sysInvokeSignedC
  split at hFast
  · cases hFast
  · rename_i hG1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hG1)]
    generalize decodeCpiInvocation _ _ _ _ _ _ _ _ _ = inv at hFast ⊢
    dsimp only at hFast ⊢
    split at hFast
    · cases hFast
    · rename_i hG2
      rw [ite_eq_right_iff.mpr (fun h => absurd h hG2)]
      split at hFast
      · cases hFast
      · rename_i hG3
        rw [ite_eq_right_iff.mpr (fun h => absurd h hG3)]
        cases hCall : fastOracleAmmCall _ inv with
        | none =>
          rw [hCall] at hFast
          cases hFast
        | some propMem =>
          rw [hCall] at hFast
          dsimp only at hFast
          rw [fastOracleAmmCall_eq hCall]
          dsimp only
          rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
          split at hFast
          · cases hFast
          · rename_i hG4
            rw [ite_eq_right_iff.mpr (fun h => absurd h hG4)]
            split at hFast
            · cases hFast
            · rename_i hG5
              rw [ite_eq_right_iff.mpr (fun h => absurd h hG5)]
              split at hFast
              · cases hFast
              · rename_i hG6
                rw [ite_eq_right_iff.mpr (fun h => absurd h hG6)]
                cases hWin : inv.infos.filterMap
                    (cpiWriteWindowOf _ propMem inv · (cpiModeOf _ inv)) with
                | nil =>
                  rw [hWin] at hFast
                  cases hFast
                | cons w ws =>
                  cases ws with
                  | cons _ _ =>
                    rw [hWin] at hFast
                    cases hFast
                  | nil =>
                    rw [hWin] at hFast
                    dsimp only at hFast
                    split at hFast
                    · cases hFast
                    · rename_i hWEq
                      have hW0 : w = ammWin0 := cpiWinEq_eq (of_not_neg hWEq)
                      subst hW0
                      rw [← hFast]
                      have hA (a : Ptr) : ([ammWin0].any (·.contains a)) = ammWin0.contains a := by
                        simp only [List.any_cons, List.any_nil, Bool.or_false]
                      simp only [hA]
                      rfl

/-- Fast equivalent of `handleTradeWithMatcher ACC_MEM_LO` for the concrete witness fixture. -/
def fastTradeWithMatcher : SolanaM Unit := do
  let f ← matcherFront ACC_MEM_LO
  let rc ← fastInvokeOracleAmm f
  SolanaM.require (rc == 0) rc
  validateMatcherHeader f.mcData f.reqSeq
  matcherBackSetup f
  settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0

#print axioms fastOracleAmmCall_eq
#print axioms fastInvokeOracleAmm_eq

end Percolator.Verify.TypedVaultLpOracleAmmFast

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmFast."
