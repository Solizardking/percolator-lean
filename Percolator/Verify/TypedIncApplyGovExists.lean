import Percolator.Verify.TypedGovPdaExec
import Percolator.Verify.TypedIncApplyGovPre

/-!
# Constructive `ApplyGovProposal` (Op 4, Rate Action `actionKind = 2`) & `IncentivesModule.dispatch`

Proves constructive execution of compiled `IncentivesModule.handleApplyGovProposal` and
`IncentivesModule.dispatch` (op 4, `ix = #[4]`) on the 4-account bundle
`(cfg, prop, applied, target)` for a passed rate-change proposal (`actionKind = 2`).
-/

namespace Percolator.Verify.TypedIncApplyGovExists

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.PeelFrameAuto
open LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrims
open Percolator.Verify.TypedGovPdaBuf Percolator.Verify.TypedGovPdaExec
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncApplyGovPre

/-- Constructive execution of compiled `IncentivesModule.dispatch` Op 4 (`ApplyGovProposal`,
    `actionKind = 2`) on `(cfg, prop, applied, target)`. -/
theorem inc_dispatch_applyGov_rate_exists {cfg : IncCfg} {propKey appliedKey targetKey : Pubkey}
    {c : Chain} {appBump : UInt8}
    (h : ApplyGovRatePre cfg propKey appliedKey targetKey c appBump) :
    let metas := applyGovMetas cfg.cfgKey propKey appliedKey targetKey
    ∃ sPost,
      handleApplyGovProposal ACC_MEM_LO (serializeTx c metas [] applyGovIx cfg.incProg) = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx c metas [] applyGovIx cfg.incProg) = .ok () sPost := by
  intro metas
  let b := applyGovBundle h
  have nd : ∀ i : Fin 4, b.nonDup i = true := fun _ => rfl
  let cRec := incCfgRecord c cfg.cfgKey
  let pRec := GovProposal.readBytes (c.acctOrEmpty propKey).data
  let aRec := AppliedProposal.readBytes (c.acctOrEmpty appliedKey).data
  have hNext := (nextCursor_chain_ok b).1
  have hWrt0 : metaIsWritable metas cfg.cfgKey = true := by
    simp [metas, applyGovMetas, mkMetas, metaIsWritable]
  have hWrt2 : metaIsWritable metas appliedKey = true := by
    simp [metas, applyGovMetas, mkMetas, metaIsWritable]
  have hCfgRec : IncentiveConfig.read b.sPre (b.dataPtr 0) = cRec :=
    readStruct b (i := 0) (nd 0) (svm_codec IncentiveConfig) (Nat.le_of_eq h.cfgLive.cfgSize.symm)
  have hPropRec : GovProposal.read b.sPre (b.dataPtr 1) = pRec :=
    readStruct b (i := 1) (nd 1) (svm_codec GovProposal) (Nat.le_of_eq h.propSz.symm)
  have hAppRec : AppliedProposal.read b.sPre (b.dataPtr 2) = aRec :=
    readStruct b (i := 2) (nd 2) (svm_codec AppliedProposal) (Nat.le_of_eq h.appSz.symm)
  have hChk0 : checkRec (b.slotPtr 0) b.progIdPtr IncentiveConfig.size INC_CFG_MAGIC b.sPre = .ok () b.sPre :=
    checkRec_bundle b (i := 0) (nd 0) h.cfgLive.cfgOwner h.cfgLive.cfgSize (by decide)
      h.cfgLive.cfgMagic
  have hChk2 := checkSized_bundle b (i := 2) (nd 2) hWrt2 h.appOwn h.appSz
  have hIsW0 : AccountView.isWritable (b.slotPtr 0) b.sPre = .ok true b.sPre :=
    hWrt0 ▸ (slotHeader b (i := 0) (nd 0)).isWritable
  have hNd1 : AccountView.requireNonDup (b.slotPtr 1) IErr.notGovernance b.sPre = .ok () b.sPre :=
    requireNonDup_bundle b (i := 1) (nd 1) IErr.notGovernance
  have hOwn1 : pubkeyEq (AccountView.ownerPtr (b.slotPtr 1))
      (b.dataPtr 0 + IncentiveConfig.govProgramOff) b.sPre = .ok true b.sPre := by
    have hL : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 1)) = cfg.govProg :=
      ((slotHeader b (i := 1) (nd 1)).owner).trans h.propOwn
    have hR : readPubkey b.sPre (b.dataPtr 0 + IncentiveConfig.govProgramOff) = cfg.govProg :=
      (congrArg IncentiveConfig.govProgram hCfgRec).trans h.cfgLive.cfgGovProg
    exact (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by simp [hL, hR], rfl⟩
  have hLen1 : AccountView.dataLen (b.slotPtr 1) b.sPre = .ok GovProposal.size b.sPre := by
    have hL := (slotHeader b (i := 1) (nd 1)).dataLen
    have hSz : (b.acct 1).data.size = GovProposal.size.toNat := h.propSz
    rw [hSz] at hL
    exact hL
  have hRlm1 : pubkeyEq (b.dataPtr 1 + GovProposal.realmOff)
      (b.dataPtr 0 + IncentiveConfig.govRealmOff) b.sPre = .ok true b.sPre := by
    have hL : readPubkey b.sPre (b.dataPtr 1 + GovProposal.realmOff) = cfg.govRealm :=
      (congrArg GovProposal.realm hPropRec).trans h.propRealm
    have hR : readPubkey b.sPre (b.dataPtr 0 + IncentiveConfig.govRealmOff) = cfg.govRealm :=
      (congrArg IncentiveConfig.govRealm hCfgRec).trans h.cfgLive.cfgGovRealm
    exact (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by simp [hL, hR], rfl⟩
  have hK0 := keyPtr_bounds b (i := 0) (nd 0)
  have hK1 := keyPtr_bounds b (i := 1) (nd 1)
  have hK2 := keyPtr_bounds b (i := 2) (nd 2)
  have hPidB := progIdPtr_bounds b
  have hk0Eq : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = cfg.cfgKey :=
    (slotHeader b (i := 0) (nd 0)).key
  have hk1Eq : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = propKey :=
    (slotHeader b (i := 1) (nd 1)).key
  have hPidEq : readPubkey b.sPre b.progIdPtr = cfg.incProg :=
    serializeTx_progId_eq c metas [] applyGovIx cfg.incProg b.hB
  have hPdaEq : tryFindPda (u32ToLeBytes TAG_INC_APPLIED ++
        memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 0)) 32 ++
        memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 1)) (32 : UInt64).toNat)
      (memReadBytes b.sPre.mem b.progIdPtr 32) = some (pubkeyToBytes appliedKey, appBump) := by
    rw [show (32 : UInt64).toNat = 32 from rfl, memReadBytes_32_eq_pubkeyToBytes,
      memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes,
      hk0Eq, hk1Eq, hPidEq]
    exact h.appPda
  obtain ⟨sPda, hPdaOk, hPdaSp, hPdaSl, -, -, -, -, -, -, -⟩ :=
    checkPdaKey_ok (s := b.sPre) (acc := b.slotPtr 2) (progId := b.progIdPtr)
      (tag := TAG_INC_APPLIED) (k1 := AccountView.keyPtr (b.slotPtr 0))
      (k2 := AccountView.keyPtr (b.slotPtr 1)) (k2Len := 32) (expected := appliedKey)
      (bump := appBump) (show STACK_MEM_LO.toNat + 104 ≤ STACK_MEM_HI.toNat from by decide)
      (Nat.le_refl _) (show STACK_MEM_HI.toNat % 8 = 0 from by decide)
      hK0.1 hK0.2 (Or.inr hK1.1) hK1.2 (by decide) hPidB.1 hPidB.2 hK2.1 hK2.2
      (slotHeader b (i := 2) (nd 2)).key hPdaEq
  have hPdaSp' : sPda.stackSp = STACK_MEM_HI - 104 := hPdaSp
  obtain ⟨sClk, hClkOk, -, -⟩ := getClockSlot_succeeds sPda
    (hPdaSp' ▸ by decide) (hPdaSp' ▸ by decide) (hPdaSp' ▸ by decide) (hPdaSp' ▸ by decide)
  have hSl : sPda.slot = c.slot := hPdaSl
  have hDdl := applyDeadlineSlot_ok (s := sClk) (vEnd := pRec.votingEndSlot)
    (delay := cfg.activationDelayEpochs) (epochLen := cfg.epochLenSlots)
    h.delayAdd2Fit h.winMulFit h.deadlineFit
  have hDdlNat : (pRec.votingEndSlot + (cfg.activationDelayEpochs + 2) * cfg.epochLenSlots).toNat =
      pRec.votingEndSlot.toNat + (cfg.activationDelayEpochs.toNat + 2) * cfg.epochLenSlots.toNat := by
    have h2Nat : (2 : UInt64).toNat = 2 := rfl
    have hD2 : (cfg.activationDelayEpochs + 2).toNat = cfg.activationDelayEpochs.toNat + 2 := by
      rw [UInt64.toNat_add, h2Nat, Nat.mod_eq_of_lt h.delayAdd2Fit]
    have hM : ((cfg.activationDelayEpochs + 2) * cfg.epochLenSlots).toNat =
        (cfg.activationDelayEpochs.toNat + 2) * cfg.epochLenSlots.toNat := by
      rw [UInt64.toNat_mul, hD2, Nat.mod_eq_of_lt h.winMulFit]
    rw [UInt64.toNat_add, hM, Nat.mod_eq_of_lt h.deadlineFit]
  have hBefore : decide (c.slot < pRec.votingEndSlot + (cfg.activationDelayEpochs + 2) * cfg.epochLenSlots) =
      true := by
    rw [decide_eq_true_iff, UInt64.lt_iff_toNat_lt, hDdlNat]
    exact h.beforeDeadline
  have hActOk := TypedIncApplyGovPre.checkedAdd64_ok (s := sClk)
    (a := (c.slot - cfg.genesisSlot) / cfg.epochLenSlots)
    (b := cfg.activationDelayEpochs) h.actEpochFit
  obtain ⟨sC1, hC1⟩ := pubkeyCopy_ok (b.dataPtr 2 + AppliedProposal.cfgOff)
    (AccountView.keyPtr (b.slotPtr 0))
    (sClk.writeU32 (b.dataPtr 2 + AppliedProposal.magicOff) INC_APPLIED_MAGIC |>.writeU8
      (b.dataPtr 2 + AppliedProposal.appliedOff) 1)
  obtain ⟨sC2, hC2⟩ := pubkeyCopy_ok (b.dataPtr 2 + AppliedProposal.proposalKeyOff)
    (AccountView.keyPtr (b.slotPtr 1)) sC1
  let cur := (c.slot - cfg.genesisSlot) / cfg.epochLenSlots
  let actEp := cur + cfg.activationDelayEpochs
  let sC3 := sC2.writeU64 (b.dataPtr 2 + AppliedProposal.proposalIdOff) pRec.proposalId
  let sC4 := sC3.writeU64 (b.dataPtr 0 + IncentiveConfig.activeMintBpsOff)
    (effValue cRec.activeMintBps cRec.pendingMintBps cRec.pendingMintActivateEpoch cur)
  let sC5 := sC4.writeU64 (b.dataPtr 0 + IncentiveConfig.pendingMintBpsOff) pRec.newValue
  let sC6 := sC5.writeU64 (b.dataPtr 0 + IncentiveConfig.pendingMintActivateEpochOff) actEp
  let sC7 := sC6.writeU64 (b.dataPtr 0 + IncentiveConfig.pendingMintPropIdOff) pRec.proposalId
  have hHand : ∃ sPost, handleApplyGovProposal ACC_MEM_LO b.sPre = .ok () sPost := by
    refine ⟨sC7, ?_⟩
    unfold handleApplyGovProposal
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [applyGovMetas, mkMetas])
    apply bind_step (hNext 0 (by decide))
    apply bind_step (hNext 1 (by decide))
    apply bind_step (hNext 2 (by decide))
    apply bind_step hChk0
    apply bind_step hIsW0
    apply req_step rfl
    apply bind_step hNd1
    apply bind_step hChk2
    apply bind_step hOwn1
    apply req_step rfl
    apply bind_step hLen1
    apply req_step (by decide)
    apply bind_step (show GovProposal.get_magic (b.dataPtr 1) b.sPre = .ok pRec.magic b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.magic hPropRec))
    apply req_step (by
      rw [h.propMag]
      decide)
    apply bind_step hRlm1
    apply req_step rfl
    apply bind_step (show GovProposal.get_passed (b.dataPtr 1) b.sPre = .ok pRec.passed b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.passed hPropRec))
    apply req_step (by
      rw [h.propPassed]
      decide)
    apply bind_step (show GovProposal.get_actionKind (b.dataPtr 1) b.sPre = .ok pRec.actionKind b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.actionKind hPropRec))
    apply bind_step (show GovProposal.get_targetKind (b.dataPtr 1) b.sPre = .ok pRec.targetKind b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.targetKind hPropRec))
    apply bind_step (show GovProposal.get_newValue (b.dataPtr 1) b.sPre = .ok pRec.newValue b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.newValue hPropRec))
    apply bind_step (show GovProposal.get_proposalId (b.dataPtr 1) b.sPre = .ok pRec.proposalId b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.proposalId hPropRec))
    apply bind_step (show GovProposal.get_votingEndSlot (b.dataPtr 1) b.sPre = .ok pRec.votingEndSlot b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.votingEndSlot hPropRec))
    apply bind_step (show IncentiveConfig.get_epochLenSlots (b.dataPtr 0) b.sPre =
      .ok cfg.epochLenSlots b.sPre from
      congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.epochLenSlots hCfgRec).trans h.cfgLive.cfgEpochLen))
    apply bind_step (show IncentiveConfig.get_genesisSlot (b.dataPtr 0) b.sPre =
      .ok cfg.genesisSlot b.sPre from
      congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.genesisSlot hCfgRec).trans h.cfgLive.cfgGenesis))
    apply bind_step (show IncentiveConfig.get_activationDelayEpochs (b.dataPtr 0) b.sPre =
      .ok cfg.activationDelayEpochs b.sPre from
      congrArg (SvmStep.ok · b.sPre)
        ((congrArg IncentiveConfig.activationDelayEpochs hCfgRec).trans h.cfgLive.cfgDelay))
    apply bind_step (show IncentiveConfig.get_maxTargets (b.dataPtr 0) b.sPre =
      .ok cfg.maxTargets b.sPre from
      congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.maxTargets hCfgRec).trans h.cfgLive.cfgMaxTargets))
    apply bind_step (show IncentiveConfig.get_targetCount (b.dataPtr 0) b.sPre = .ok cRec.targetCount b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.targetCount hCfgRec))
    apply bind_step (show IncentiveConfig.get_activeMintBps (b.dataPtr 0) b.sPre = .ok cRec.activeMintBps b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.activeMintBps hCfgRec))
    apply bind_step (show IncentiveConfig.get_pendingMintBps (b.dataPtr 0) b.sPre = .ok cRec.pendingMintBps b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.pendingMintBps hCfgRec))
    apply bind_step (show IncentiveConfig.get_pendingMintActivateEpoch (b.dataPtr 0) b.sPre =
      .ok cRec.pendingMintActivateEpoch b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.pendingMintActivateEpoch hCfgRec))
    apply bind_step (show AppliedProposal.get_applied (b.dataPtr 2) b.sPre = .ok aRec.applied b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg AppliedProposal.applied hAppRec))
    apply bind_step hPdaOk
    rw [h.propKind]
    dsimp only
    apply bind_step (hSl ▸ hClkOk)
    apply bind_step hDdl
    apply req_step (by
      rw [h.appFresh]
      decide)
    apply req_step (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
      exact ⟨h.epochLenPos, h.nowGeGen⟩)
    apply req_step (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      exact ⟨h.delayGe1, UInt64.le_iff_toNat_le.mp h.propValLe⟩)
    apply req_step hBefore
    apply bind_step hActOk
    apply bind_step (show AppliedProposal.set_magic (b.dataPtr 2) INC_APPLIED_MAGIC sClk = .ok () _ from rfl)
    apply bind_step (show AppliedProposal.set_applied (b.dataPtr 2) 1 _ = .ok () _ from rfl)
    apply bind_step (show AppliedProposal.copy_cfg (b.dataPtr 2) (AccountView.keyPtr (b.slotPtr 0)) _ =
      .ok () sC1 from hC1)
    apply bind_step (show AppliedProposal.copy_proposalKey (b.dataPtr 2)
      (AccountView.keyPtr (b.slotPtr 1)) sC1 = .ok () sC2 from hC2)
    apply bind_step (show AppliedProposal.set_proposalId (b.dataPtr 2) pRec.proposalId sC2 = .ok () _ from rfl)
    apply req_step h.promotableOk
    apply bind_step (show IncentiveConfig.set_activeMintBps (b.dataPtr 0) _ _ = .ok () _ from rfl)
    apply bind_step (show IncentiveConfig.set_pendingMintBps (b.dataPtr 0) _ _ = .ok () _ from rfl)
    apply bind_step (show IncentiveConfig.set_pendingMintActivateEpoch (b.dataPtr 0) _ _ = .ok () _ from rfl)
    exact rfl
  obtain ⟨sPost, hH⟩ := hHand
  have hDisp : IncentivesModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost := by
    rw [inc_dispatch_eq_prefix_route]
    have hPre : incOpPrefix ACC_MEM_LO b.sPre = .ok 4 b.sPre := by
      unfold incOpPrefix
      apply bind_step (parseIxOnly_ok b)
      apply req_step (by simp [ixSlice, applyGovIx, ByteArray.size])
      have hB0 : b.sPre.readU8 ((ixSlice b).ptr + UInt64.ofNat 0) = 4 :=
        (readIxByte b (off := 0) (by decide)).trans rfl
      exact congrArg (SvmStep.ok · b.sPre) hB0
    apply bind_step hPre
    simpa [incRoute] using hH
  exact ⟨sPost, hH, hDisp⟩

end Percolator.Verify.TypedIncApplyGovExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncApplyGovExists."
