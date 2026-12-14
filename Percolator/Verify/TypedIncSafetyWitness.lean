import Percolator.Verify.TypedIncSafetyTrace
import Percolator.Verify.TypedIncInitPoolExists
import Percolator.Verify.TypedGovWitnessFixture

/-!
# Concrete Multi-Step Incentives Mint-Cap & Projection Non-Vacuity Witness

Closes Deliverable 4 (Incentives half) of issue `#154`: constructs a concrete compiled
`IncentivesModule.dispatch` trace starting from canonical-PDA genesis `witnessIncChain0`
(`incAuth` bump `250`, `incTarget` bump `253`, `incPool0` bump `255`):
1. `InitEpochPool` (op 1, `epoch = 0`): initializes `witnessIncPool0` from `magic = 0` to
   `INC_POOL_MAGIC`, `epoch = 0`, `epochMintCap = 500`, `totalMinted = 0`, `totalScore = 0`,
   preserving `IncCfgLive`, `IncPoolsSafe`, and `splMintSupply = 0`.
2. `slotTick 260`: advances past epoch 0 + submission grace window (`250`).

Simultaneously inhabits:
- `TypedIncDispatchStep.CompiledIncTrace` + `compiled_inc_trace_mint_cap_and_supply`,
- `TypedIncSafetyTrace.compiled_inc_trace_projects_to_targetClaimTrace`,
- `TypedIncSafetyTrace.compiled_inc_trace_projects_to_claimTrace`.
-/

namespace Percolator.Verify.TypedIncSafetyWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDispatchStep
open Percolator.Verify.TypedIncSafetyTrace Percolator.Verify.TypedIncInitPoolRun
open Percolator.Verify.TypedIncInitPoolExists Percolator.Verify.TypedGovWitnessFixture

def witnessIncProg : Pubkey := ⟨20, 0, 0, 0⟩
def witnessIncCfgKey : Pubkey := ⟨22, 0, 0, 0⟩
def witnessIncMint : Pubkey := ⟨23, 0, 0, 0⟩
def witnessIncTgtSeed : Pubkey := ⟨25, 0, 0, 0⟩
def witnessIncRcptProg : Pubkey := ⟨27, 0, 0, 0⟩
def witnessIncTarget : Pubkey := ⟨29, 0, 0, 0⟩

/-- Canonical PDA of `[TAG_INC_MINT, witnessIncCfgKey]` under `witnessIncProg` (`bump = 255`). -/
def witnessIncAuth : Pubkey :=
  ⟨2214950511083815641, 10605697105175762856, 8663382010340533989, 15271822549612564864⟩

/-- Canonical PDA of `[TAG_INC_POOL, witnessIncTarget, epoch=0]` (`bump = 255`). -/
def witnessIncPool0 : Pubkey :=
  ⟨5910655061710177987, 3981370613794279238, 5816894202505384099, 16056526947156477274⟩

def witnessIncCfg : IncCfg where
  incProg := witnessIncProg
  cfgKey := witnessIncCfgKey
  mintKey := witnessIncMint
  incAuthKey := witnessIncAuth
  govProg := witnessGovProg
  govRealm := witnessRealm
  initEpochMint := 1000
  rampStep := 0
  terminalEpochMint := 1000
  epochLenSlots := 100
  genesisSlot := 100
  activationDelayEpochs := 1
  maxTargets := 4
  bump := 255

private def witnessIncCfgData : ByteArray :=
  wU32 INC_CFG_MAGIC ++ ByteArray.mk #[1, 255, 0, 0] ++
    wPubkey witnessIncMint ++ wPubkey witnessGovProg ++ wPubkey witnessRealm ++
    wU64 1000 ++ wU64 0 ++ wU64 1000 ++ wU64 100 ++ wU64 100 ++ wU64 1 ++ wU64 4 ++
    wU64 10000 ++ wU64 0 ++ wU64 0 ++ wU64 1 ++ wU64 0 ++ wU64 5000

private def witnessIncMintData : ByteArray :=
  wU32 1 ++ wPubkey witnessIncAuth ++ wU64 0 ++ ByteArray.mk #[6, 1] ++ wZeros 36

private def witnessIncTargetData : ByteArray :=
  wU32 INC_TARGET_MAGIC ++ ByteArray.mk #[0, 0, 0, 0] ++
    wPubkey witnessIncCfgKey ++ wPubkey witnessIncTgtSeed ++ wPubkey witnessIncRcptProg ++
    wU64 5000 ++ wU64 0 ++ wU64 0 ++ wU64 0 ++ wU64 0

private def witnessIncAccts : List ChainAcct :=
  [⟨witnessIncCfgKey, witnessIncProg, 1000000, witnessIncCfgData, false⟩,
   ⟨witnessIncMint, splTokenProgId, 1000000, witnessIncMintData, false⟩,
   ⟨witnessIncTarget, witnessIncProg, 1000000, witnessIncTargetData, false⟩,
   ⟨witnessIncPool0, witnessIncProg, 1000000, wZeros 104, false⟩]

/-- Concrete genesis chain (`slot = 100`) with live `IncentiveConfig`, live SPL mint owned by
    canonical `witnessIncAuth`, active `witnessIncTarget` (`weight = 5000 bps`), and fresh
    `witnessIncPool0` (`magic = 0`). -/
def witnessIncChain0 : Chain where
  accts := fun k => witnessIncAccts.find? (fun a => a.key == k)
  slot := 100
  keysConsistent := by
    intro k a h
    simpa only [beq_iff_eq] using List.find?_some h

theorem witnessIncCfg_wf : witnessIncCfg.WellFormed := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change ed25519IsOffCurve witnessIncAuth = true
    decide +kernel

private theorem witnessIncCfg_rec :
    incCfgRecord witnessIncChain0 witnessIncCfg.cfgKey =
      { magic := INC_CFG_MAGIC, version := 1, pdaBump := 255, mint := witnessIncMint,
        govProgram := witnessGovProg, govRealm := witnessRealm, initEpochMint := 1000,
        rampStep := 0, terminalEpochMint := 1000, epochLenSlots := 100, genesisSlot := 100,
        activationDelayEpochs := 1, maxTargets := 4, activeMintBps := 10000,
        pendingMintBps := 0, pendingMintActivateEpoch := 0, targetCount := 1,
        pendingMintPropId := 0, weightReserve := 5000 } := by
  decide +kernel

private theorem witnessIncTarget_rec :
    IncentiveTarget.readBytes (witnessIncChain0.acctOrEmpty witnessIncTarget).data =
      { magic := INC_TARGET_MAGIC, targetKind := 0, cfg := witnessIncCfgKey,
        targetKey := witnessIncTgtSeed, receiptProgram := witnessIncRcptProg,
        activeWeight := 5000, pendingWeight := 0, pendingActivateEpoch := 0,
        targetIndex := 0, pendingPropId := 0 } := by
  decide +kernel

theorem witnessIncCfg_live0 : IncCfgLive witnessIncCfg witnessIncChain0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  all_goals
    rw [witnessIncCfg_rec]
    try rfl

theorem witnessIncPool0_pda :
    tryFindPda (u32ToLeBytes TAG_INC_POOL ++ pubkeyToBytes witnessIncTarget ++ u64ToLeBytes 0)
      (pubkeyToBytes witnessIncProg) = some (pubkeyToBytes witnessIncPool0, 255) := by
  decide +kernel

private theorem witnessInc_genesis : IncGenesis witnessIncCfg witnessIncChain0 := by
  have hNoLive : ∀ k, ¬ IncPoolLive witnessIncCfg k witnessIncChain0 := by
    intro k hL
    have hMag := hL.magic
    by_cases h1 : k = witnessIncCfgKey
    · subst h1
      exact absurd hMag (by decide +kernel)
    · by_cases h2 : k = witnessIncMint
      · subst h2
        exact absurd hMag (by decide +kernel)
      · by_cases h3 : k = witnessIncTarget
        · subst h3
          exact absurd hMag (by decide +kernel)
        · by_cases h4 : k = witnessIncPool0
          · subst h4
            exact absurd hMag (by decide +kernel)
          · have hNone : witnessIncChain0.accts k = none := by
              unfold witnessIncChain0 witnessIncAccts
              simp [List.find?, beq_eq_false_iff_ne.mpr (Ne.symm h1),
                beq_eq_false_iff_ne.mpr (Ne.symm h2), beq_eq_false_iff_ne.mpr (Ne.symm h3),
                beq_eq_false_iff_ne.mpr (Ne.symm h4)]
            have hSz : (witnessIncChain0.acctOrEmpty k).data.size = 0 := by
              unfold Chain.acctOrEmpty
              rw [hNone]
              rfl
            have := hL.size
            rw [hSz] at this
            exact absurd this (by decide)
  refine ⟨witnessIncCfg_live0, fun k hL => False.elim (hNoLive k hL), fun k => ?_⟩
  unfold livePoolMinted
  dsimp only
  split
  · rename_i hCond
    exact False.elim (hNoLive k ⟨hCond.1, hCond.2.1, hCond.2.2.1, hCond.2.2.2⟩)
  · rfl

/-- **Concrete Multi-Step Incentives Compiled Mint-Cap & Projection Non-Vacuity Witness**:
    Executes compiled `IncentivesModule.dispatch` op 1 (`InitEpochPool`, `epoch = 0`, canonical
    PDA `bump = 255`) followed by `slotTick 260`, inhabiting `CompiledIncTrace`,
    `compiled_inc_trace_mint_cap_and_supply`, `TargetClaimTrace` projection, and `ClaimTrace`
    projection. -/
theorem inc_safety_and_projection_witness
    (hUniq : PdaTargetSeedUnique witnessIncCfg.incAuthKey
      (pda3SeedsBytes TAG_INC_MINT witnessIncCfg.cfgKey witnessIncCfg.bump)
      (pubkeyToBytes witnessIncCfg.incProg)) :
    let poolOf : Nat → Pubkey := fun _ => witnessIncPool0
    let cap := baseEpochMintNat witnessIncCfg.initEpochMint.toNat witnessIncCfg.rampStep.toNat
      witnessIncCfg.terminalEpochMint.toNat
    ∃ cFinal : Chain,
      CompiledIncTrace witnessIncCfg witnessIncChain0 cFinal 0 ∧
      IncCfgLive witnessIncCfg cFinal ∧
      IncPoolsSafe witnessIncCfg cFinal ∧
      IncPoolLive witnessIncCfg witnessIncPool0 cFinal ∧
      (incPoolRecord cFinal witnessIncPool0).epochMintCap = 500 ∧
      (incPoolRecord cFinal witnessIncPool0).totalMinted = 0 ∧
      (splMintSupply cFinal witnessIncCfg.mintKey).toNat = 0 ∧
      TargetClaimTrace ([witnessIncPool0].map TypedGovSafetyDefs.pubkeyToNat) (fun _ => UInt64.size)
        (pubkeyLedgerMap witnessIncCfg cFinal [witnessIncPool0]) 0 ∧
      ClaimTrace cap 1 (fun e => if e < 1 then livePoolMinted witnessIncCfg cFinal (poolOf e) else 0) 0 := by
  have hPre : InitPoolPre witnessIncCfg witnessIncTarget witnessIncPool0 witnessIncChain0 0 255 := by
    refine ⟨?_, witnessIncCfg_live0, by decide +kernel, by decide +kernel,
      by rw [witnessIncTarget_rec],
      by rw [witnessIncTarget_rec]
         rfl,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      witnessIncPool0_pda,
      by decide,
      by decide,
      by decide,
      by decide,
      by rw [witnessIncCfg_rec]
         decide,
      by rw [witnessIncTarget_rec]
         decide⟩
    unfold InitPoolKeysDistinct initPoolMetas mkMetas
    decide +kernel
  obtain ⟨sPool, -, hDisp1, -, hLive1, hRec1, hClean1⟩ := inc_dispatch_initEpochPool_exists hPre
  let c1 := commitTx witnessIncChain0
    (initPoolMetas witnessIncCfg.cfgKey witnessIncTarget witnessIncPool0) [] sPool
  have hB1 := initPoolBounds hPre
  have hMint1Eq : splMintSupply c1 witnessIncMint = splMintSupply witnessIncChain0 witnessIncMint := by
    have hM := hClean1 witnessIncMint (by decide)
    unfold splMintSupply Chain.acctOrEmpty
    rw [hM]
  have hMinted1Eq : ∀ k, livePoolMinted witnessIncCfg c1 k = livePoolMinted witnessIncCfg witnessIncChain0 k := by
    intro k
    by_cases hk : k = witnessIncPool0
    · subst hk
      have h0 : livePoolMinted witnessIncCfg witnessIncChain0 witnessIncPool0 = 0 :=
        witnessInc_genesis.zeroMinted witnessIncPool0
      rw [h0]
      unfold livePoolMinted
      rw [hRec1]
      dsimp only
      split
      · rfl
      · rfl
    · have hc := hClean1 k hk
      unfold livePoolMinted incPoolRecord Chain.acctOrEmpty
      rw [hc]
  have hStep1 : CompiledIncStep witnessIncCfg witnessIncChain0 c1 none 0 :=
    CompiledIncStep.incDispatch hB1 (by simp) hUniq hDisp1 ⟨rfl, hMint1Eq, hMinted1Eq⟩
  have hTr1 : CompiledIncTrace witnessIncCfg witnessIncChain0 c1 0 :=
    CompiledIncTrace.step (CompiledIncTrace.genesis witnessInc_genesis) hStep1
  let c2 : Chain := { c1 with slot := 260 }
  have hTr2 : CompiledIncTrace witnessIncCfg witnessIncChain0 c2 0 :=
    CompiledIncTrace.step hTr1 (CompiledIncStep.slotTick 260 (by
      have : c1.slot = 100 := rfl
      rw [this]
      decide))
  obtain ⟨hCL2, hPS2, hSup2⟩ := compiled_inc_trace_mint_cap_and_supply witnessIncCfg_wf hTr2
  have hSup0 : (splMintSupply witnessIncChain0 witnessIncCfg.mintKey).toNat = 0 := by decide +kernel
  have hSup2Eq : (splMintSupply c2 witnessIncCfg.mintKey).toNat = 0 := by
    rw [hSup2, hSup0]
  have hLive2 : IncPoolLive witnessIncCfg witnessIncPool0 c2 :=
    ⟨hLive1.ownerProg, hLive1.size, hLive1.magic, hLive1.cfgMatch⟩
  have hCap2 : (incPoolRecord c2 witnessIncPool0).epochMintCap = 500 := by
    change (incPoolRecord c1 witnessIncPool0).epochMintCap = 500
    rw [congrArg EpochPool.epochMintCap hRec1]
    unfold initPoolCapNat
    rw [witnessIncCfg_rec, witnessIncTarget_rec]
    decide +kernel
  have hMnt2 : (incPoolRecord c2 witnessIncPool0).totalMinted = 0 := by
    change (incPoolRecord c1 witnessIncPool0).totalMinted = 0
    exact congrArg EpochPool.totalMinted hRec1
  obtain ⟨subCum, hTProj0, -, hSubLe, -⟩ :=
    compiled_inc_trace_projects_to_targetClaimTrace [witnessIncPool0]
      (List.pairwise_singleton _ _)
      (fun _ => UInt64.size) (fun _ _ _ _ => Nat.le_of_lt (UInt64.toNat_lt _)) hTr2
  have hSubZero : subCum = 0 := Nat.le_zero.mp hSubLe
  rw [hSubZero] at hTProj0
  have hCProj := compiled_inc_trace_zero_claims_projects_to_claimTrace (E := 1)
    (fun _ => witnessIncPool0) hTr2
  exact ⟨c2, hTr2, hCL2, hPS2, hLive2, hCap2, hMnt2, hSup2Eq, hTProj0, hCProj⟩

end Percolator.Verify.TypedIncSafetyWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncSafetyWitness."
