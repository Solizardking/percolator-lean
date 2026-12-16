import Percolator.Verify.AbstractCensorshipBounds
import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.AbstractCompanionSuiteAmm
import Percolator.Verify.AbstractCompanionSuiteLimit
import Percolator.Verify.AbstractCompanionSuiteVault
import Percolator.Verify.AbstractExitGame
import Percolator.Verify.AbstractGovernanceSpecsAlgebra
import Percolator.Verify.AbstractGovernanceSpecsClose
import Percolator.Verify.AbstractGovernanceSpecsFrame
import Percolator.Verify.AbstractGovernanceSpecsPda
import Percolator.Verify.AbstractGovernanceSpecsStory
import Percolator.Verify.AbstractGovernanceSpecsVote
import Percolator.Verify.AbstractIncentivesSpecs
import Percolator.Verify.AbstractIncentivesSpecsApplied
import Percolator.Verify.AbstractIncentivesSpecsApply
import Percolator.Verify.AbstractIncentivesSpecsClose
import Percolator.Verify.AbstractIncentivesSpecsMint
import Percolator.Verify.AbstractIncentivesSpecsRegistry
import Percolator.Verify.AbstractIncentivesSpecsSchedule
import Percolator.Verify.AbstractIncentivesSpecsSubmit
import Percolator.Verify.AbstractInsuranceSpecs
import Percolator.Verify.AbstractInsuranceSpecsCpi
import Percolator.Verify.AbstractInsuranceSpecsDeposit
import Percolator.Verify.AbstractInsuranceSpecsDepositRun
import Percolator.Verify.AbstractInsuranceSpecsLayout
import Percolator.Verify.AbstractInsuranceSpecsModel
import Percolator.Verify.AbstractInsuranceSpecsTrace
import Percolator.Verify.AbstractInsuranceSpecsWithdraw
import Percolator.Verify.AbstractKernelSpecs
import Percolator.Verify.AbstractKernelSpecsCtx
import Percolator.Verify.AbstractKernelSpecsFirewall
import Percolator.Verify.AbstractKernelSpecsLegs
import Percolator.Verify.AbstractKernelSpecsMath
import Percolator.Verify.AbstractKernelSpecsRealize
import Percolator.Verify.AbstractKernelSpecsSync
import Percolator.Verify.AbstractRelyGuarantee
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.AbstractSimpleSpecsA
import Percolator.Verify.AbstractSimpleSpecsB
import Percolator.Verify.AbstractSimpleSpecsC
import Percolator.Verify.AbstractToken2022VaultCpi
import Percolator.Verify.AbstractToken2022VaultCpiExtFrame
import Percolator.Verify.AbstractToken2022VaultCpiFinalize
import Percolator.Verify.AbstractToken2022VaultCpiMirrorRun
import Percolator.Verify.AbstractToken2022VaultCpiPrep
import Percolator.Verify.AbstractToken2022VaultCpiResults
import Percolator.Verify.AbstractToken2022VaultCpiSlots
import Percolator.Verify.AbstractToken2022VaultCpiTypes
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.AbstractTradeAndLiqSpecsA
import Percolator.Verify.AbstractTradeAndLiqSpecsB
import Percolator.Verify.AbstractTradeAndLiqSpecsNetted
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.AbstractVaultSpecsFinalize
import Percolator.Verify.AbstractVaultSpecsFresh
import Percolator.Verify.AbstractVaultSpecsTransfers
import Percolator.Verify.AbstractWorld
import Percolator.Verify.PromiseCertifiedForward
import Percolator.Verify.PromiseCompBackwardSafety
import Percolator.Verify.PromiseCompanionFootprintsA
import Percolator.Verify.PromiseCompanionFootprintsB
import Percolator.Verify.PromiseCompanionFootprintsC
import Percolator.Verify.PromiseCompanionFootprintsD
import Percolator.Verify.PromiseCoreBackwardSafety
import Percolator.Verify.PromiseCoreBufferProvenance
import Percolator.Verify.PromiseCoreCompiledBridge
import Percolator.Verify.PromiseCoreConservation
import Percolator.Verify.PromiseCoreCustodyNi
import Percolator.Verify.PromiseCoreFlatExit
import Percolator.Verify.PromiseCoreFullFrame
import Percolator.Verify.PromiseCoreHandlerFootprints
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.PromiseCoreKernelFwdA
import Percolator.Verify.PromiseCoreKernelFwdB
import Percolator.Verify.PromiseCoreKernelFwdC
import Percolator.Verify.PromiseCoreLiqAndAdl
import Percolator.Verify.PromiseCoreMatcherFootprints
import Percolator.Verify.PromiseCoreMatcherLoops
import Percolator.Verify.PromiseCoreMatcherTrade
import Percolator.Verify.PromiseCoreMultiDex
import Percolator.Verify.PromiseCoreOracleFrame
import Percolator.Verify.PromiseCoreOutageWindDown
import Percolator.Verify.PromiseCoreSimpleFootprints
import Percolator.Verify.PromiseCoreSlotFootprints
import Percolator.Verify.PromiseCoreTradeFootprints
import Percolator.Verify.PromiseCoreTradeFwd
import Percolator.Verify.PromiseCoreTradePrefixFwd
import Percolator.Verify.PromiseCoreWindDownCranksFwd
import Percolator.Verify.PromiseCoreWindDownOpsFwd
import Percolator.Verify.PromiseCoreWorld
import Percolator.Verify.PromiseCrossProgram6
import Percolator.Verify.PromiseGovIncRewardFwd
import Percolator.Verify.PromiseGovIncRewardFwdKit
import Percolator.Verify.PromiseGovernanceAndIncentives
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Verify.PromiseInsBufExitRuns
import Percolator.Verify.PromiseInsuranceLp
import Percolator.Verify.PromiseInsuranceTxSpecs
import Percolator.Verify.PromiseLinkedCoreCpi
import Percolator.Verify.PromiseLpExitGame
import Percolator.Verify.PromiseMasterIndex
import Percolator.Verify.PromiseRewardAndOracles
import Percolator.Verify.PromiseToken2022Trace
import Percolator.Verify.PromiseVaultDelayedExitFwd
import Percolator.Verify.PromiseVaultDelayedExitFwdBase
import Percolator.Verify.PromiseVaultDelayedExitFwdPfl
import Percolator.Verify.PromiseVaultDelayedExitFwdRequest
import Percolator.Verify.PromiseVaultDelayedExitFwdWithdraw
import Percolator.Verify.PromiseVaultDelayedExitFwdWithdrawPre
import Percolator.Verify.PromiseVaultLp
import Percolator.Verify.PromiseVaultWithdrawStack
import Percolator.Verify.PureTradeCore
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.TypedCertifiedCore
import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedCertifiedElfNonVacuity
import Percolator.Verify.TypedCertifiedEvilMatcher
import Percolator.Verify.TypedCertifiedEwmaOracle
import Percolator.Verify.TypedCertifiedGovernanceModule
import Percolator.Verify.TypedCertifiedIncentivesModule
import Percolator.Verify.TypedCertifiedIndex
import Percolator.Verify.TypedCertifiedInsuranceModule
import Percolator.Verify.TypedCertifiedLimitMatcher
import Percolator.Verify.TypedCertifiedMatcher
import Percolator.Verify.TypedCertifiedOracleAdapter
import Percolator.Verify.TypedCertifiedOracleAmmMatcher
import Percolator.Verify.TypedCertifiedPercolatorVault
import Percolator.Verify.TypedCertifiedRewardModule
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedCompanionFixes
import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.TypedInsCpiForward
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedRewardModuleSpecs
import Percolator.Verify.TypedToken2022Guard
import Percolator.Verify.TypedToken2022InitFixture
import LeanSVM.Verify.Hygiene

/-!
# Typed Core proof hygiene

Run LeanSVM's pinned audit on the source theorems and the facade. The audit includes
private declarations and checks both statement hygiene and transitive kernel axioms.
The trailing dot on each prefix delimits the namespace.

The `AbstractKernelSpecs*.lean` modules declare their theorems in `Percolator.Core.Kernels.Specs`
(plus five helper theorems in `Percolator.Verify.KernelSpecs`). All other proof modules live under
`Percolator.Verify.*`. Auditing `"Percolator.Core.Kernels.Specs."` and `"Percolator.Verify."` covers
`8,205` namespace-audited theorems on this tree (`449` under the first prefix, `7,756` under the second).
-/

namespace Percolator.Verify.TypedHygieneCheck

open Lean Elab Command

/-- Attach source locations to the names printed by LeanSVM's audit. Its existential
findings use the user name, while its axiom findings use the environment name. -/
private def locateFindings (nsPrefix report : String) : MetaM String := do
  let env ← getEnv
  let mut declarations : Std.HashMap String Name := {}
  for (name, info) in env.constants do
    let userName := (privateToUserName? name).getD name
    if userName.toString.startsWith nsPrefix then
      if let .thmInfo _ := info then
        declarations := declarations.insert name.toString name
        declarations := declarations.insert userName.toString name

  let mut lines := #[]
  for line in report.splitOn "\n" do
    let theoremName := (line.splitOn ": ").head!
    let mut diagnostic := line
    if let some name := declarations[theoremName]? then
      if let some ranges ← findDeclarationRanges? name then
        let moduleName := (← findModuleOf? name).getD env.mainModule
        let file := moduleName.toString.replace "." "/"
        diagnostic := s!"{file}.lean:{ranges.selectionRange.pos.line}: {line}"
    lines := lines.push diagnostic
  return String.intercalate "\n" lines.toList

private def parseHygieneShards : IO Nat := do
  match ← IO.getEnv "PERCOLATOR_HYGIENE_SHARDS" with
  | none => return 8
  | some raw =>
    let trimmed := raw.trimAscii.toString
    if trimmed.isEmpty then
      return 8
    match trimmed.toNat? with
    | some n => return n
    | none => throw (IO.userError s!"invalid PERCOLATOR_HYGIENE_SHARDS value '{raw}'")

private def verifySubPrefix (userString : String) : Option String :=
  match userString.splitOn "." with
  | "Percolator" :: "Verify" :: seg :: _ :: _ =>
    some ("Percolator.Verify." ++ seg ++ ".")
  | "Percolator" :: "Verify" :: seg :: [] =>
    some ("Percolator.Verify." ++ seg)
  | _ => none

private def collectVerifyBins (env : Environment) (numShards : Nat) :
    Except String (Nat × Array (Nat × Array String)) := do
  let verifyPfx := "Percolator.Verify."
  let mut counts : Std.HashMap String Nat := {}
  let mut expectedTotal := 0
  for (n, info) in env.constants do
    if let .thmInfo _ := info then
      let userName := (Lean.privateToUserName? n).getD n
      let userString := userName.toString
      if userString.startsWith verifyPfx then
        expectedTotal := expectedTotal + 1
        let some sub := verifySubPrefix userString
          | throw s!"Unable to derive sub-prefix for `{userString}`"
        counts := counts.insert sub (counts.getD sub 0 + 1)
  if expectedTotal == 0 then
    throw s!"Statement hygiene audit: 0 theorems matched prefix `{verifyPfx}`."
  let sorted := counts.toArray.qsort fun a b =>
    if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let mut partitionSum := 0
  for (_, cnt) in sorted do
    partitionSum := partitionSum + cnt
  if partitionSum != expectedTotal then
    throw s!"Partition theorem count mismatch: {partitionSum} != {expectedTotal}"
  let binCount := Nat.min numShards sorted.size
  let mut bins : Array (Nat × Array String) := Array.replicate binCount (0, #[])
  for (sub, cnt) in sorted do
    let mut bestIdx := 0
    let mut bestLoad := (bins[0]!).1
    for i in [1:binCount] do
      let load := (bins[i]!).1
      if load < bestLoad then
        bestIdx := i
        bestLoad := load
    bins := bins.modify bestIdx fun (load, pfxs) => (load + cnt, pfxs.push sub)
  return (expectedTotal, bins)

private def parsePassedCounts (stdout : String) : Except String (Nat × Nat) := do
  let passedPfx := "[Hygiene & Axiom Audit PASSED] "
  let mut lineCount := 0
  let mut thmSum := 0
  for line in stdout.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      continue
    if !trimmed.startsWith passedPfx then
      throw s!"Unexpected hygiene audit output line: {trimmed}"
    let rest := (trimmed.drop passedPfx.length).toString
    let countTok := (rest.splitOn " ").head!
    let some cnt := countTok.toNat?
      | throw s!"Failed to parse audited theorem count from: {trimmed}"
    lineCount := lineCount + 1
    thmSum := thmSum + cnt
  return (lineCount, thmSum)

private def runSequentialAudit (nsPrefix : String) : TermElabM Bool := do
  try
    LeanSVM.Verify.Hygiene.auditNamespace nsPrefix
    return true
  catch ex =>
    let report ← ex.toMessageData.toString
    let located ← locateFindings nsPrefix report
    logError m!"{nsPrefix}\n{located}"
    return false

private def spawnAuditTask (prefixes : List String)
    (coreCtx : Core.Context) (coreState : Core.State) (metaCtx : Meta.Context) :
    IO (Task (Except IO.Error (String × Unit))) :=
  IO.asTask do
    IO.FS.withIsolatedStreams (isolateStderr := false) do
      let ((), _, _) ← (LeanSVM.Verify.Hygiene.auditNamespaces prefixes).toIO
        coreCtx coreState metaCtx {}
      pure ()

-- Log each failed audit as a build error and continue so all namespaces are checked.
#eval show CommandElabM Unit from liftTermElabM do
  let shards ← parseHygieneShards
  if shards ≤ 1 then
    for nsPrefix in [
      "Percolator.Core.Kernels.Specs.",
      "Percolator.Verify."
    ] do
      let _ ← runSequentialAudit nsPrefix
  else
    let env := (← getEnv).setExporting false
    let (expectedTotal, bins) ← IO.ofExcept <| (collectVerifyBins env shards).mapError IO.userError
    let coreCtx ← readThe Core.Context
    let coreState ← getThe Core.State
    let cleanCoreState : Core.State :=
      { coreState with messages := {}, traceState := {}, cache := {}, infoState := {} }
    let metaCtx ← readThe Meta.Context
    let coreTask ← spawnAuditTask ["Percolator.Core.Kernels.Specs."] coreCtx cleanCoreState metaCtx
    let mut shardTasks := #[]
    for (expectedLoad, pfxs) in bins do
      let t ← spawnAuditTask pfxs.toList coreCtx cleanCoreState metaCtx
      shardTasks := shardTasks.push (expectedLoad, pfxs.size, t)
    let coreRes ← IO.wait coreTask
    match coreRes with
    | .ok (coreOut, ()) =>
      let trimmed := coreOut.trimAscii.toString
      if !trimmed.isEmpty then
        IO.println trimmed
    | .error err =>
      let ok ← runSequentialAudit "Percolator.Core.Kernels.Specs."
      if ok then
        logError m!"Sharded core hygiene audit task failed: {err.toString}"
    let mut firstErr : Option IO.Error := none
    let mut auditedTotal := 0
    let mut countErr : Option String := none
    for (expectedLoad, pfxCount, t) in shardTasks do
      match ← IO.wait t with
      | .ok (shardOut, ()) =>
        match parsePassedCounts shardOut with
        | .ok (lineCount, thmSum) =>
          if lineCount != pfxCount then
            countErr := countErr.orElse fun _ =>
              some s!"Shard line count mismatch: expected {pfxCount}, got {lineCount}"
          else if thmSum != expectedLoad then
            countErr := countErr.orElse fun _ =>
              some s!"Shard theorem count mismatch: audited {thmSum} != expected {expectedLoad}"
          auditedTotal := auditedTotal + thmSum
        | .error msg =>
          countErr := countErr.orElse fun _ => some msg
      | .error err =>
        firstErr := firstErr.orElse fun _ => some err
    if let some err := firstErr then
      let ok ← runSequentialAudit "Percolator.Verify."
      if ok then
        logError m!"Sharded verify hygiene audit task failed: {err.toString}"
    else if let some msg := countErr then
      logError m!"Sharded verify hygiene audit verification failed: {msg}"
    else if auditedTotal != expectedTotal then
      logError m!"Sharded verify theorem count mismatch: audited {auditedTotal} != total {expectedTotal}"
    else
      IO.println (s!"[Hygiene & Axiom Audit PASSED] {auditedTotal} theorems under `Percolator.Verify.` " ++
        s!"({bins.size} shards): 0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound].")

end Percolator.Verify.TypedHygieneCheck
