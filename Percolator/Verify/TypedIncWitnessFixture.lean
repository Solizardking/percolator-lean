import Percolator.Verify.TypedIncSafetyTrace
import Percolator.Verify.TypedGovWitnessFixture

/-!
# Concrete Incentives Fixture With Canonical PDAs

Provides canonical-PDA concrete accounts (`incAuth` bump `255`, `incTarget` bump `254`,
`incPool0` bump `255`, `incChk` bump `254`) and genesis proofs for `TypedIncSafetyWitness`.
-/

namespace Percolator.Verify.TypedIncWitnessFixture

open LeanSVM LeanSVM.Verify
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDispatchStep
open Percolator.Verify.TypedGovWitnessFixture

def witnessIncProg : Pubkey := ⟨20, 0, 0, 0⟩
def witnessIncCfgKey : Pubkey := ⟨22, 0, 0, 0⟩
def witnessIncMint : Pubkey := ⟨23, 0, 0, 0⟩
def witnessIncTgtSeed : Pubkey := ⟨25, 0, 0, 0⟩
def witnessIncRcptProg : Pubkey := ⟨27, 0, 0, 0⟩
def witnessIncReceipt : Pubkey := ⟨30, 0, 0, 0⟩
/-- Genuine on-curve RFC 8032 Ed25519 user signer pubkey. -/
def witnessIncOwner : Pubkey :=
  ⟨13189549630638545623, 4181421597044657109, 2676166062905680142, 1896305677284541103⟩
def witnessIncDestTok : Pubkey := ⟨32, 0, 0, 0⟩

/-- Canonical PDA of `[TAG_INC_MINT, witnessIncCfgKey]` under `witnessIncProg` (`bump = 255`). -/
def witnessIncAuth : Pubkey :=
  ⟨2214950511083815641, 10605697105175762856, 8663382010340533989, 15271822549612564864⟩

/-- Canonical PDA of `[TAG_INC_TARGET, witnessIncCfgKey, witnessIncTgtSeed]` (`bump = 254`). -/
def witnessIncTarget : Pubkey :=
  ⟨11490567974760557182, 15767883612243695233, 11568336815129770223, 1305676484240063783⟩

/-- Canonical PDA of `[TAG_INC_POOL, witnessIncTarget, epoch=0]` (`bump = 255`). -/
def witnessIncPool0 : Pubkey :=
  ⟨2615547289006810408, 16579474028278130739, 2131092832742589700, 7303329246904720768⟩

/-- Canonical PDA of `[TAG_INC_CHK, witnessIncCfgKey, witnessIncReceipt]` (`bump = 254`). -/
def witnessIncChk : Pubkey :=
  ⟨12400545939676623165, 7507336126048456841, 14428551681639818181, 9564756168015128804⟩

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

private def witnessIncReceiptData : ByteArray :=
  wU32 VAULT_RECEIPT_MAGIC ++ wZeros 4 ++
    wPubkey witnessIncTgtSeed ++ wPubkey witnessIncOwner ++
    wU64 1000 ++ wZeros 8 ++ wU64 0 ++ wZeros 8 ++ wU64 100 ++ wU64 0 ++ wZeros 32

private def witnessIncDestTokData : ByteArray :=
  wPubkey witnessIncMint ++ wPubkey witnessIncOwner ++ wU64 0 ++
    wZeros 36 ++ ByteArray.mk #[1] ++ wZeros 56

private def witnessIncAccts : List ChainAcct :=
  [⟨witnessIncCfgKey, witnessIncProg, 1000000, witnessIncCfgData, false⟩,
   ⟨witnessIncMint, splTokenProgId, 1000000, witnessIncMintData, false⟩,
   ⟨witnessIncTarget, witnessIncProg, 1000000, witnessIncTargetData, false⟩,
   ⟨witnessIncPool0, witnessIncProg, 1000000, wZeros 104, false⟩,
   ⟨witnessIncChk, witnessIncProg, 1000000, wZeros 160, false⟩,
   ⟨witnessIncReceipt, witnessIncRcptProg, 1000000, witnessIncReceiptData, false⟩,
   ⟨witnessIncOwner, witnessIncOwner, 1000000, ByteArray.empty, false⟩,
   ⟨witnessIncDestTok, splTokenProgId, 1000000, witnessIncDestTokData, false⟩,
   ⟨witnessIncAuth, witnessIncProg, 1000000, ByteArray.empty, false⟩,
   ⟨splTokenProgId, splTokenProgId, 1000000, ByteArray.empty, true⟩]

/-- Concrete genesis chain (`slot = 100`) with live `IncentiveConfig`, live SPL mint owned by
    canonical `witnessIncAuth`, canonical `witnessIncTarget` (`bump = 254`, `weight = 5000 bps`),
    fresh `witnessIncPool0` & `witnessIncChk`, active vault receipt (`shares = 1000`), and
    initialized SPL destination token account. -/
def witnessIncChain0 : Chain where
  accts := fun k => witnessIncAccts.find? (fun a => a.key == k)
  slot := 100
  keysConsistent := by
    intro k a h
    simpa only [beq_iff_eq] using List.find?_some h

theorem witnessIncOwner_onCurve : ed25519IsOffCurve witnessIncOwner = false := by
  decide +kernel

theorem witnessIncCfg_wf : witnessIncCfg.WellFormed := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change ed25519IsOffCurve witnessIncAuth = true
    decide +kernel

theorem witnessIncCfg_rec :
    incCfgRecord witnessIncChain0 witnessIncCfg.cfgKey =
      { magic := INC_CFG_MAGIC, version := 1, pdaBump := 255, mint := witnessIncMint,
        govProgram := witnessGovProg, govRealm := witnessRealm, initEpochMint := 1000,
        rampStep := 0, terminalEpochMint := 1000, epochLenSlots := 100, genesisSlot := 100,
        activationDelayEpochs := 1, maxTargets := 4, activeMintBps := 10000,
        pendingMintBps := 0, pendingMintActivateEpoch := 0, targetCount := 1,
        pendingMintPropId := 0, weightReserve := 5000 } := by
  decide +kernel

theorem witnessIncTarget_rec :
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

theorem witnessIncTarget_pda :
    tryFindPda (u32ToLeBytes TAG_INC_TARGET ++ pubkeyToBytes witnessIncCfgKey ++
        pubkeyToBytes witnessIncTgtSeed)
      (pubkeyToBytes witnessIncProg) = some (pubkeyToBytes witnessIncTarget, 254) := by
  decide +kernel

theorem witnessIncPool0_pda :
    tryFindPda (u32ToLeBytes TAG_INC_POOL ++ pubkeyToBytes witnessIncTarget ++ u64ToLeBytes 0)
      (pubkeyToBytes witnessIncProg) = some (pubkeyToBytes witnessIncPool0, 255) := by
  decide +kernel

theorem witnessIncChk_pda :
    tryFindPda (u32ToLeBytes TAG_INC_CHK ++ pubkeyToBytes witnessIncCfgKey ++
        pubkeyToBytes witnessIncReceipt)
      (pubkeyToBytes witnessIncProg) = some (pubkeyToBytes witnessIncChk, 254) := by
  decide +kernel

theorem witnessInc_genesis : IncGenesis witnessIncCfg witnessIncChain0 := by
  have hNoLive : ∀ k, ¬ IncPoolLive witnessIncCfg k witnessIncChain0 := by
    intro k hL
    have hSz := hL.size
    have hMag := hL.magic
    by_cases h1 : k = witnessIncCfgKey
    · subst h1
      exact absurd hSz (by decide +kernel)
    · by_cases h2 : k = witnessIncMint
      · subst h2
        exact absurd hSz (by decide +kernel)
      · by_cases h3 : k = witnessIncTarget
        · subst h3
          exact absurd hSz (by decide +kernel)
        · by_cases h4 : k = witnessIncPool0
          · subst h4
            exact absurd hMag (by decide +kernel)
          · by_cases h5 : k = witnessIncChk
            · subst h5
              exact absurd hSz (by decide +kernel)
            · by_cases h6 : k = witnessIncReceipt
              · subst h6
                exact absurd hSz (by decide +kernel)
              · by_cases h7 : k = witnessIncOwner
                · subst h7
                  exact absurd hSz (by decide +kernel)
                · by_cases h8 : k = witnessIncDestTok
                  · subst h8
                    exact absurd hSz (by decide +kernel)
                  · by_cases h9 : k = witnessIncAuth
                    · subst h9
                      exact absurd hSz (by decide +kernel)
                    · by_cases h10 : k = splTokenProgId
                      · subst h10
                        exact absurd hSz (by decide +kernel)
                      · have hNone : witnessIncChain0.accts k = none := by
                          unfold witnessIncChain0 witnessIncAccts
                          simp [List.find?, beq_eq_false_iff_ne.mpr (Ne.symm h1),
                            beq_eq_false_iff_ne.mpr (Ne.symm h2), beq_eq_false_iff_ne.mpr (Ne.symm h3),
                            beq_eq_false_iff_ne.mpr (Ne.symm h4), beq_eq_false_iff_ne.mpr (Ne.symm h5),
                            beq_eq_false_iff_ne.mpr (Ne.symm h6), beq_eq_false_iff_ne.mpr (Ne.symm h7),
                            beq_eq_false_iff_ne.mpr (Ne.symm h8), beq_eq_false_iff_ne.mpr (Ne.symm h9),
                            beq_eq_false_iff_ne.mpr (Ne.symm h10)]
                        have hZ : (witnessIncChain0.acctOrEmpty k).data.size = 0 := by
                          unfold Chain.acctOrEmpty
                          rw [hNone]
                          rfl
                        rw [hZ] at hSz
                        exact absurd hSz (by decide)
  refine ⟨witnessIncCfg_live0, fun k hL => False.elim (hNoLive k hL), fun k => ?_⟩
  unfold livePoolMinted
  dsimp only
  split
  · rename_i hCond
    exact False.elim (hNoLive k ⟨hCond.1, hCond.2.1, hCond.2.2.1, hCond.2.2.2⟩)
  · rfl

theorem incCfgLive_of_accts {c c' : Chain}
    (hCfg : c'.accts witnessIncCfg.cfgKey = c.accts witnessIncCfg.cfgKey)
    (hMint : c'.accts witnessIncCfg.mintKey = c.accts witnessIncCfg.mintKey)
    (hL : IncCfgLive witnessIncCfg c) : IncCfgLive witnessIncCfg c' := by
  have hCR : incCfgRecord c' witnessIncCfg.cfgKey = incCfgRecord c witnessIncCfg.cfgKey := by
    unfold incCfgRecord Chain.acctOrEmpty
    rw [hCfg]
  have hCA : c'.acctOrEmpty witnessIncCfg.cfgKey = c.acctOrEmpty witnessIncCfg.cfgKey := by
    unfold Chain.acctOrEmpty
    rw [hCfg]
  have hMA : c'.acctOrEmpty witnessIncCfg.mintKey = c.acctOrEmpty witnessIncCfg.mintKey := by
    unfold Chain.acctOrEmpty
    rw [hMint]
  refine ⟨hCfg ▸ hL.cfgExists, hCA ▸ hL.cfgOwner, hCA ▸ hL.cfgSize,
    hCR ▸ hL.cfgMagic, hCR ▸ hL.cfgBump, hCR ▸ hL.cfgMint, hCR ▸ hL.cfgGovProg,
    hCR ▸ hL.cfgGovRealm, hCR ▸ hL.cfgInitMint, hCR ▸ hL.cfgRamp, hCR ▸ hL.cfgTerminal,
    hCR ▸ hL.cfgEpochLen, hCR ▸ hL.cfgGenesis, hCR ▸ hL.cfgDelay, hCR ▸ hL.cfgMaxTargets,
    hMint ▸ hL.mintExists, hMA ▸ hL.mintOwner, hMA ▸ hL.mintSize, hMA ▸ hL.mintInit,
    hMA ▸ hL.mintAuthSome, hMA ▸ hL.mintAuth⟩

theorem isSome_of_data_size_pos {c : Chain} {k : Pubkey} (hPos : 0 < (c.acctOrEmpty k).data.size) :
    (c.accts k).isSome = true := by
  by_cases hE : (c.accts k).isSome = true
  · exact hE
  · have hN : c.accts k = none := Option.not_isSome_iff_eq_none.mp (by simpa using hE)
    have hZ : (c.acctOrEmpty k).data.size = 0 := by
      unfold Chain.acctOrEmpty
      rw [hN]
      rfl
    omega

end Percolator.Verify.TypedIncWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncWitnessFixture."
