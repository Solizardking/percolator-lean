import Percolator.Verify.TypedVaultLpOracleAmmCpiCongr

/-!
CPI guard bundle, shifted `readU32`/`readU64` congruence, and `fastInvokeOracleAmm` step
evaluation helper for `TypedVaultLpOracleAmmStep2` (Issues #131, #150, Astra 6.3 P0 fix).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmCpiAux

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedVaultLpOracleAmmFront Percolator.Verify.TypedVaultLpOracleAmmHandler
open Percolator.Verify.TypedVaultLpWitnessFixture Percolator.Verify.TypedVaultLpOracleAmmFixture
open Percolator.Verify.TypedVaultLpOracleAmmFast Percolator.Verify.TypedVaultLpOracleAmmFastMem
open Percolator.Verify.TypedVaultLpOracleAmmStep1 Percolator.Verify.TypedVaultLpOracleAmmCpiCongr

def ammCpiGuardsOk : Bool :=
  isProgInvBool sampleMatcherProgId ammSMFastMem ammInv &&
  (match resolveCpiInfos ammSMFastMem ammInv with | some r => cpiInfoListEq r ammResolved | none => false) &&
  (cpiCalleeAccSpecsOf ammSMFastMem ammInv ammResolved == ammSpecs) &&
  cpiMetaAllowsWrite ammSMFastMem ammInv ammInfo0 && !cpiMetaAllowsWrite ammSMFastMem ammInv ammInfo1 &&
  !cpiMetaAllowsWrite ammSMFastMem ammInv ammInfo2 &&
  memEq32 ammSMFastMem ammInfo0.ownerPtr ammInv.progKeyPtr &&
  !memEq32 ammSMFastMem ammInfo1.ownerPtr ammInv.progKeyPtr &&
  !memEq32 ammSMFastMem ammInfo2.ownerPtr ammInv.progKeyPtr &&
  (ammCallerPrivs 17179923032 == some (false, true)) && (ammCallerPrivs 17179946024 == some (false, false)) &&
  (ammCallerPrivs 17179901384 == some (false, true)) &&
  (memReadU64 ammSMFastMem (ammInfo0.lamportsPtr + 8) == 1856) &&
  memEq32 ammSMFastMem 17179922968 17179922968 && !memEq32 ammSMFastMem 17179922968 17179945960 &&
  memEq32 ammSMFastMem 17179945960 17179945960 && !memEq32 ammSMFastMem 17179922968 17179901320 &&
  !memEq32 ammSMFastMem 17179945960 17179901320 && memEq32 ammSMFastMem 17179901320 17179901320

theorem ammCpiGuards_dec : ammCpiGuardsOk = true := by decide +kernel

theorem readU32_shift {s1 s2 : SvmState} {p q : Ptr}
    (h : ∀ j < 4, s1.mem (p + UInt64.ofNat j) = s2.mem (q + UInt64.ofNat j)) :
    s1.readU32 p = s2.readU32 q := by
  have h0 := h 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at h0
  unfold SvmState.readU32
  rw [h0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, h 1 (by decide),
    show (2 : UInt64) = UInt64.ofNat 2 from rfl, h 2 (by decide),
    show (3 : UInt64) = UInt64.ofNat 3 from rfl, h 3 (by decide)]

theorem readU64_shift {s1 s2 : SvmState} {p q : Ptr}
    (h : ∀ j < 8, s1.mem (p + UInt64.ofNat j) = s2.mem (q + UInt64.ofNat j)) :
    s1.readU64 p = s2.readU64 q := by
  have hLo : s1.readU32 p = s2.readU32 q := readU32_shift fun j hj => h j (by omega)
  have hHi : s1.readU32 (p + 4) = s2.readU32 (q + 4) :=
    readU32_shift fun j hj => by
      rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_assoc, u64_add_assoc,
        ← UInt64.ofNat_add]
      exact h (4 + j) (by omega)
  unfold SvmState.readU64
  rw [hLo, hHi]

theorem fastInvoke_step_eq (sM : SvmState) (propMem : Ptr → UInt8)
    (hPriv : cpiPrivilegesValid sM.mem (smInv sM) = true)
    (hInfV : cpiAccountInfosValid (smInv sM) = true)
    (hBs : sM.cpiBaselineMem = none) (hLk : sM.linkedCalleeProgs = [])
    (hTx : sM.txDataAllocated = 0) (hInfos : (smInv sM).infos = ammResolved)
    (hCall : fastOracleAmmCall sM.mem (smInv sM) = some propMem)
    (hGrow : cpiTotalDataIncrease sM.mem propMem (smInv sM) ammResolved = 0)
    (hLens : cpiDataLensValid sM.mem propMem (smInv sM) ammResolved = true)
    (hWins : ammResolved.filterMap (cpiWriteWindowOf sM.mem propMem (smInv sM) · .direct) = [ammWin0]) :
    ∃ sC, fastInvokeOracleAmm ammF sM = .ok 0 sC ∧
      sC.stackSp = sM.stackSp ∧ sC.slot = sM.slot ∧
      sC.mem = fun a => if ammWin0.contains a then propMem a else sM.mem a := by
  have hMode : cpiModeOf sM (smInv sM) = .direct := by
    unfold cpiModeOf
    rw [hLk]
    rfl
  let retPair := match sM.cpiReturnDataHandler sM.mem (smInv sM) with
    | none => ([], []) | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)
  let sC : SvmState :=
    { sM with
      mem := fun a => if ammWin0.contains a then propMem a else sM.mem a
      txDataAllocated := 0
      returnData := retPair.1
      returnDataProgramId := retPair.2
      cpiBaselineMem := none
      cpiTrace := sM.cpiTrace ++ [smInv sM] }
  refine ⟨sC, ?_, rfl, rfl, rfl⟩
  unfold fastInvokeOracleAmm
  rw [show (ammF.wire.1 == 0 || (ammF.wire.2.2 != 0 && ammF.wire.2.1 == 0) ||
      ammF.wire.2.2 > 255) = false from by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show decodeCpiInvocation sM.mem ammF.wire.1 ammF.wire.2.1 ammF.wire.2.2 0 0
      sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges = smInv sM from rfl,
    hPriv, hInfV, hBs, hCall]
  dsimp only
  rw [hMode, hInfos, hGrow, hTx, hLens, hWins]
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, Option.isSome_none, Bool.false_and,
    ↓reduceIte, show cpiWinEq ammWin0 ammWin0 = true from by decide,
    show (CpiWritebackMode.direct == CpiWritebackMode.committed) = false from rfl,
    show (0 : UInt64) + 0 = 0 from rfl, show decide ((0 : UInt64) < 0) = false from by decide,
    show decide ((0 : UInt64) > MAX_TX_DATA_ALLOC) = false from by decide]
  dsimp only [sC, retPair]
  generalize sM.cpiReturnDataHandler sM.mem (smInv sM) = r
  cases r with
  | none => rfl
  | some pr => cases pr.2.isEmpty with | false => rfl | true => rfl

#print axioms fastInvoke_step_eq

end Percolator.Verify.TypedVaultLpOracleAmmCpiAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmCpiAux."
