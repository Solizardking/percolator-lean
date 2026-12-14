import Percolator.Verify.TypedIncInitPoolRun

/-!
# Constructive `InitEpochPool` (Op 1) & `IncentivesModule.dispatch`

Proves constructive execution of compiled `IncentivesModule.handleInitEpochPool` and
`IncentivesModule.dispatch` (op 1) on the canonical 3-account bundle `(cfg, target, pool)`,
initializing a fresh `EpochPool` (`magic = 0 → INC_POOL_MAGIC`, `totalMinted = 0`, `totalScore = 0`,
`epoch = epoch`, `epochMintCap = targetCap`) while preserving all other accounts unchanged.
-/

namespace Percolator.Verify.TypedIncInitPoolExists

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrims
open Percolator.Verify.TypedGovPdaBuf Percolator.Verify.TypedGovPdaExec
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncInitPoolRun

private def initPoolBundle {cfg : IncCfg} {targetKey poolKey : Pubkey} {c : Chain}
    {epoch : UInt64} {pBump : UInt8} (h : InitPoolPre cfg targetKey poolKey c epoch pBump) :
    TxSlotBundle c (initPoolMetas cfg.cfgKey targetKey poolKey) [] (initPoolIx epoch) cfg.incProg 3 :=
  mkBundle h.dist (by simp [initPoolMetas, mkMetas, MAX_TX_ACCOUNTS])
    (by
      rw [initPoolIx_size]
      decide) fun m hm => by
    simp only [initPoolMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact h.cfgLive.cfgSize ▸ by decide
    · exact h.tgtSz ▸ by decide
    · exact h.poolSz ▸ by decide

/-- Agave transaction bounds for `initPoolMetas` and `initPoolIx`. -/
theorem initPoolBounds {cfg : IncCfg} {targetKey poolKey : Pubkey} {c : Chain}
    {epoch : UInt64} {pBump : UInt8} (h : InitPoolPre cfg targetKey poolKey c epoch pBump) :
    AgaveTxBounds c (initPoolMetas cfg.cfgKey targetKey poolKey) [] (initPoolIx epoch) :=
  (initPoolBundle h).hB

private theorem initPool_of_bundle {cfg : IncCfg} {targetKey poolKey : Pubkey} {c : Chain}
    {epoch : UInt64} {pBump : UInt8}
    (b : TxSlotBundle c (initPoolMetas cfg.cfgKey targetKey poolKey) []
      (initPoolIx epoch) cfg.incProg 3)
    (nd : ∀ i : Fin 3, b.nonDup i = true)
    (h : InitPoolPre cfg targetKey poolKey c epoch pBump) :
    let metas := initPoolMetas cfg.cfgKey targetKey poolKey
    let ix := initPoolIx epoch
    ∃ sPost,
      handleInitEpochPool ACC_MEM_LO b.sPre = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      let c' := commitTx c metas [] sPost
      executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [] ix = c' ∧
      IncPoolLive cfg poolKey c' ∧
      incPoolRecord c' poolKey =
        { magic := INC_POOL_MAGIC, cfg := cfg.cfgKey, epoch := epoch,
          epochMintCap := UInt64.ofNat (initPoolCapNat cfg targetKey c epoch),
          totalScore := 0, totalMinted := 0, target := targetKey } ∧
      (∀ k, k ≠ poolKey → c'.accts k = c.accts k) := by
  intro metas ix
  let cRec := incCfgRecord c cfg.cfgKey
  let tRec := IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data
  let bps := effValue cRec.activeMintBps cRec.pendingMintBps cRec.pendingMintActivateEpoch epoch
  let tW := effValue tRec.activeWeight tRec.pendingWeight tRec.pendingActivateEpoch epoch
  let base := baseEpochMint cfg.initEpochMint cfg.rampStep cfg.terminalEpochMint epoch
  let budgetNat := floorMulDiv base.toNat bps.toNat BPS_DEN.toNat
  let capNat := floorMulDiv budgetNat tW.toNat BPS_DEN.toNat
  have hNext := (nextCursor_chain_ok b).1
  have hWrt2 : metaIsWritable metas poolKey = true := by
    simp [metas, initPoolMetas, mkMetas, metaIsWritable]
  have hCfgRec : IncentiveConfig.read b.sPre (b.dataPtr 0) = cRec :=
    readStruct b (i := 0) (nd 0) (svm_codec IncentiveConfig) (Nat.le_of_eq h.cfgLive.cfgSize.symm)
  have hTgtRec : IncentiveTarget.read b.sPre (b.dataPtr 1) = tRec :=
    readStruct b (i := 1) (nd 1) (svm_codec IncentiveTarget) (Nat.le_of_eq h.tgtSz.symm)
  have hPoolRec : EpochPool.read b.sPre (b.dataPtr 2) = incPoolRecord c poolKey :=
    readStruct b (i := 2) (nd 2) (svm_codec EpochPool) (Nat.le_of_eq h.poolSz.symm)
  have hChk0 : checkRec (b.slotPtr 0) b.progIdPtr IncentiveConfig.size INC_CFG_MAGIC b.sPre = .ok () b.sPre :=
    checkRec_bundle b (i := 0) (nd 0) h.cfgLive.cfgOwner h.cfgLive.cfgSize (by decide) h.cfgLive.cfgMagic
  have hChk1 := checkRec_bundle b (i := 1) (nd 1) h.tgtOwn h.tgtSz (by decide) h.tgtMag
  have hChk2 := checkSized_bundle b (i := 2) (nd 2) hWrt2 h.poolOwn h.poolSz
  have hReqC : IncentiveTarget.require_cfg (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0))
      IErr.cfgMismatch b.sPre = .ok () b.sPre :=
    requirePubkey_ok (((congrArg IncentiveTarget.cfg hTgtRec).trans h.tgtCfg).trans
      ((slotHeader b (i := 0) (nd 0)).key).symm)
  have hEpRead : b.sPre.readU64 ((ixSlice b).ptr + 1) = epoch :=
    (readIxWord b (off := 1) (by
      rw [initPoolIx_size]
      decide)).trans (mkIxU8U64_arg 1 epoch)
  have hK0 := keyPtr_bounds b (i := 0) (nd 0)
  have hK1 := keyPtr_bounds b (i := 1) (nd 1)
  have hK2 := keyPtr_bounds b (i := 2) (nd 2)
  have hIxB := ixPtr_add1_bounds b (by
    rw [initPoolIx_size]
    decide)
  have hPidB := progIdPtr_bounds b
  have hk0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = cfg.cfgKey :=
    (slotHeader b (i := 0) (nd 0)).key
  have hk1 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = targetKey :=
    (slotHeader b (i := 1) (nd 1)).key
  have hPidEq : readPubkey b.sPre b.progIdPtr = cfg.incProg :=
    serializeTx_progId_eq c metas [] ix cfg.incProg b.hB
  have hPdaEq : tryFindPda (u32ToLeBytes TAG_INC_POOL ++
        memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 1)) 32 ++
        memReadBytes b.sPre.mem ((ixSlice b).ptr + 1) (8 : UInt64).toNat)
      (memReadBytes b.sPre.mem b.progIdPtr 32) = some (pubkeyToBytes poolKey, pBump) := by
    rw [show (8 : UInt64).toNat = 8 from rfl, memReadBytes_32_eq_pubkeyToBytes,
      memReadBytes_32_eq_pubkeyToBytes, memReadBytes_8_u64 hEpRead, hk1, hPidEq]
    exact h.poolPda
  obtain ⟨sPda, hPdaOk, hPdaSp, hPdaSl, -, -, -, -, -, -, hPdaFr⟩ :=
    checkPdaKey_ok (s := b.sPre) (acc := b.slotPtr 2) (progId := b.progIdPtr)
      (tag := TAG_INC_POOL) (k1 := AccountView.keyPtr (b.slotPtr 1))
      (k2 := (ixSlice b).ptr + 1) (k2Len := 8) (expected := poolKey) (bump := pBump)
      (show STACK_MEM_LO.toNat + 104 ≤ STACK_MEM_HI.toNat from by decide) (Nat.le_refl _)
      (show STACK_MEM_HI.toNat % 8 = 0 from by decide)
      hK1.1 hK1.2 (Or.inr hIxB.1) hIxB.2 (by decide) hPidB.1 hPidB.2 hK2.1 hK2.2
      (slotHeader b (i := 2) (nd 2)).key hPdaEq
  have hPdaSp' : sPda.stackSp = STACK_MEM_HI - 104 := hPdaSp
  obtain ⟨sClk, hClkOk, hClkSp, hClkFr⟩ := getClockSlot_succeeds sPda
    (hPdaSp' ▸ by decide) (hPdaSp' ▸ by decide) (hPdaSp' ▸ by decide) (hPdaSp' ▸ by decide)
  have hClkSp' : sClk.stackSp = STACK_MEM_HI - 104 - 40 := by rw [hClkSp, hPdaSp']
  have hDenNe : BPS_DEN ≠ 0 := by decide
  have hBudLe : budgetNat ≤ base.toNat :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left base.toNat h.bpsLe)
      (Nat.le_of_eq (Nat.mul_comm _ _)))
  have hBudFit : budgetNat < 2 ^ 64 := Nat.lt_of_le_of_lt hBudLe base.toNat_lt
  obtain ⟨epochBudget, sM1, hMul1, hBudEq, -, hSt1, hFrM1, -⟩ :=
    MathSpecs.mulDiv64_succeeds_full base bps BPS_DEN sClk hDenNe hBudFit
      ⟨hClkSp' ▸ by decide, hClkSp' ▸ by decide⟩
  have hCapLe : capNat ≤ budgetNat :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left budgetNat h.weightLe)
      (Nat.le_of_eq (Nat.mul_comm _ _)))
  have hCapFit : floorMulDiv epochBudget.toNat tW.toNat BPS_DEN.toNat < 2 ^ 64 := by
    rw [hBudEq]
    exact Nat.lt_of_le_of_lt hCapLe hBudFit
  obtain ⟨targetCap, sM2, hMul2, hCapEq, -, -, hFrM2, -⟩ :=
    MathSpecs.mulDiv64_succeeds_full epochBudget tW BPS_DEN sM1 hDenNe hCapFit
      ⟨by
        have h1 := hSt1.1
        rw [hClkSp'] at h1
        have hS : STACK_MEM_LO.toNat + 8 ≤ (STACK_MEM_HI - 104 - 40 : UInt64).toNat - 8 := by decide
        omega, by
        have h2 := hSt1.2
        rw [hClkSp'] at h2
        have hS : (STACK_MEM_HI - 104 - 40 : UInt64).toNat ≤ STACK_MEM_HI.toNat := by decide
        omega⟩
  have hCapU64 : targetCap = UInt64.ofNat capNat := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change targetCap.toNat = (UInt64.ofNat capNat).toNat
    rw [hCapEq, hBudEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hCapLe hBudFit)]
  have hFrAllPre : MemStackOr b.sPre sM2 (fun _ => False) := by
    have hFrClk : MemStackOr b.sPre sClk (fun _ => False) :=
      memStackOr_trans_same hPdaFr fun x hx => hClkFr x fun hin => by
        have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
        unfold inSpan at hin
        rw [hPdaSp'] at hin
        have : (STACK_MEM_HI - 104 - 40 : UInt64).toNat + (40 : UInt64).toNat ≤ STACK_MEM_HI.toNat := by decide
        omega
    exact memStackOr_trans_same hFrClk (memStackOr_trans_same
      (fun x hx => hFrM1 x fun hLt => hx (Or.inl hLt))
      (fun x hx => hFrM2 x fun hLt => hx (Or.inl hLt)))
  have hSp2 : SpanValid (b.dataPtr 2) EpochPool.size := dataPtr_spanValid b (i := 2) (nd 2) h.poolSz
  have hD20 : spansDisjoint (b.dataPtr 2) EpochPool.size (AccountView.keyPtr (b.slotPtr 0)) 32 :=
    slots_disjoint (slot_data_span (b := b) (i := 2) (nd 2) (w := EpochPool.size) (h.poolSz ▸ Nat.le_add_right _ _))
      (slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (nd 0) (by
        unfold slotSize
        have : ABI.accKeyOffset.toNat = 8 := rfl
        have : (32 : UInt64).toNat = 32 := rfl
        omega)) (by decide) (nd 2) (nd 0)
  have hD21 : spansDisjoint (b.dataPtr 2) EpochPool.size (AccountView.keyPtr (b.slotPtr 1)) 32 :=
    slots_disjoint (slot_data_span (b := b) (i := 2) (nd 2) (w := EpochPool.size) (h.poolSz ▸ Nat.le_add_right _ _))
      (slot_subspan (b := b) (i := 1) (off := ABI.accKeyOffset) (w := 32) (nd 1) (by
        unfold slotSize
        have : ABI.accKeyOffset.toNat = 8 := rfl
        have : (32 : UInt64).toNat = 32 := rfl
        omega)) (by decide) (nd 2) (nd 1)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hK0Lo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 0)).toNat := hK0.1
  have hK0Hi : (AccountView.keyPtr (b.slotPtr 0)).toNat + 32 < 2 ^ 64 := hK0.2
  have hK1Lo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 1)).toNat := hK1.1
  have hK1Hi : (AccountView.keyPtr (b.slotPtr 1)).toNat + 32 < 2 ^ 64 := hK1.2
  have hk0M2 : readPubkey sM2 (AccountView.keyPtr (b.slotPtr 0)) = cfg.cfgKey :=
    (readPubkey_eq_of_mem_agree (by omega) fun x hx => hFrAllPre x fun hBad => hBad.elim
      (fun hLt => by
        unfold inSpanNat at hx
        omega) False.elim).trans hk0
  have hk1M2 : readPubkey sM2 (AccountView.keyPtr (b.slotPtr 1)) = targetKey :=
    (readPubkey_eq_of_mem_agree (by omega) fun x hx => hFrAllPre x fun hBad => hBad.elim
      (fun hLt => by
        unfold inSpanNat at hx
        omega) False.elim).trans hk1
  obtain ⟨s1, s2, s3, s4, s5, s6, sPost, hW1, hW2, hW3, hW4, hW5, hW6, hW7, hFrPost, hPoolPost⟩ :=
    initPool_writes_exec hSp2 hD20 hD21 (by omega) (by omega) (by omega) (by omega) hk0M2 hk1M2 hFrAllPre
  have hSlPda : sPda.slot = c.slot := hPdaSl
  have hRun : handleInitEpochPool ACC_MEM_LO b.sPre = .ok () sPost :=
    initPool_step_core (parseIxOnly_ok b)
      (by simp [initPoolMetas, mkMetas, ixSlice, initPoolIx, mkIxU8U64_size])
      (hNext 0 (by decide)) (hNext 1 (by decide)) hChk0 hChk1 hChk2 hReqC
      (congrArg (SvmStep.ok · b.sPre) ((congrArg EpochPool.magic hPoolRec).trans h.poolFresh))
      (congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.initEpochMint hCfgRec).trans h.cfgLive.cfgInitMint))
      (congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.rampStep hCfgRec).trans h.cfgLive.cfgRamp))
      (congrArg (SvmStep.ok · b.sPre)
        ((congrArg IncentiveConfig.terminalEpochMint hCfgRec).trans h.cfgLive.cfgTerminal))
      (congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.epochLenSlots hCfgRec).trans h.cfgLive.cfgEpochLen))
      (congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.genesisSlot hCfgRec).trans h.cfgLive.cfgGenesis))
      (congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.activeMintBps hCfgRec))
      (congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.pendingMintBps hCfgRec))
      (congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.pendingMintActivateEpoch hCfgRec))
      (congrArg (SvmStep.ok · b.sPre) hEpRead)
      (congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveTarget.activeWeight hTgtRec))
      (congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveTarget.pendingWeight hTgtRec))
      (congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveTarget.pendingActivateEpoch hTgtRec))
      hPdaOk (hSlPda ▸ hClkOk)
      (by
        have hEL : (0 : UInt64) < cfg.epochLenSlots :=
          UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < cfg.epochLenSlots.toNat from h.epochLenPos)
        simp [hEL, UInt64.le_iff_toNat_le.mpr h.slotGeGen])
      (by simp [h.curEpoch])
      (by
        have hBpsU : effValue cRec.activeMintBps cRec.pendingMintBps cRec.pendingMintActivateEpoch epoch ≤ BPS_DEN :=
          UInt64.le_iff_toNat_le.mpr h.bpsLe
        simp [UInt64.le_iff_toNat_le.mpr h.initLeTerm, hBpsU])
      (decide_eq_true (UInt64.le_iff_toNat_le.mpr h.weightLe))
      hMul1 hMul2 hW1 hW2 hW3 hW4 hW5 hW6 hW7
  have hDisp : IncentivesModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost := by
    have hTag : b.sPre.readU8 ((ixSlice b).ptr + 0) = 1 := by
      simpa [initPoolIx, u64_add_0] using (readIxByte b (off := 0) (by
        rw [initPoolIx_size]
        decide)).trans (mkIxU8U64_tag 1 epoch)
    unfold IncentivesModule.dispatch
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [ixSlice, initPoolIx, mkIxU8U64_size])
    apply bind_step (show loadU8 (ixSlice b).ptr 0 b.sPre = .ok 1 b.sPre from
      congrArg (SvmStep.ok · b.sPre) hTag)
    exact hRun
  have hExec : executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [] ix =
      commitTx c metas [] sPost := by
    unfold executeChainTxn
    change (match IncentivesModule.dispatch ACC_MEM_LO b.sPre with
      | .ok () sPost' => commitTx c metas [] sPost'
      | .err _ _ => c) = _
    rw [hDisp]
  have hFrDirty : MemStackOr b.sPre sPost (b.inDirtyDataSlots [2]) :=
    hFrPost.weaken fun x hx => ⟨2, by decide, nd 2, dirty_inSlot b (i := 2) (nd 2) (off := 0)
      (w := EpochPool.size) (by
        change 0 + EpochPool.size.toNat ≤ (c.acctOrEmpty poolKey).data.size
        rw [h.poolSz]
        omega) (by simpa [u64_add_0] using hx)⟩
  obtain ⟨pOld, hpOld⟩ := Option.isSome_iff_exists.mp h.poolEx
  have hPSzOld : pOld.data.size = EpochPool.size.toNat := by simpa [Chain.acctOrEmpty, hpOld] using h.poolSz
  have hPOwnOld : pOld.owner = cfg.incProg := by simpa [Chain.acctOrEmpty, hpOld] using h.poolOwn
  obtain ⟨-, hPOwn', hPSz', hPRec'⟩ :=
    commitTx_struct_readback b hFrDirty (i := 2) (nd 2) hpOld hWrt2 (svm_codec EpochPool) hPSzOld
  have hRecFinal : incPoolRecord (commitTx c metas [] sPost) poolKey =
      { magic := INC_POOL_MAGIC, cfg := cfg.cfgKey, epoch := epoch,
        epochMintCap := UInt64.ofNat capNat, totalScore := 0, totalMinted := 0, target := targetKey } :=
    hPRec'.trans (hCapU64 ▸ hPoolPost)
  have hLive' : IncPoolLive cfg poolKey (commitTx c metas [] sPost) :=
    ⟨hPOwn'.trans hPOwnOld, hPSz'.trans hPSzOld, by simp [hRecFinal], by simp [hRecFinal]⟩
  have hClean : ∀ k, k ≠ poolKey → (commitTx c metas [] sPost).accts k = c.accts k := by
    intro k hk
    refine commitTx_clean_of_dataWrites b hFrDirty ?_ ?_
    · intro i _ hki hIn
      have h2 : i.val = 2 := by simpa using hIn
      exact hk (hki.symm.trans (by
        have : i = 2 := Fin.ext h2
        subst this
        rfl))
    · intro _
      unfold metaIsWritable initPoolMetas mkMetas
      simp [Ne.symm hk]
  exact ⟨sPost, hRun, hDisp, hExec, hLive', hRecFinal, hClean⟩

/-- **Constructive `InitEpochPool` (op 1)**: executes compiled `handleInitEpochPool` and
    `IncentivesModule.dispatch`, initializing `poolKey` from `magic = 0` to `INC_POOL_MAGIC`. -/
theorem inc_dispatch_initEpochPool_exists {cfg : IncCfg} {targetKey poolKey : Pubkey} {c : Chain}
    {epoch : UInt64} {pBump : UInt8} (h : InitPoolPre cfg targetKey poolKey c epoch pBump) :
    let metas := initPoolMetas cfg.cfgKey targetKey poolKey
    let ix := initPoolIx epoch
    let s0 := serializeTx c metas [] ix cfg.incProg
    ∃ sPost,
      handleInitEpochPool ACC_MEM_LO s0 = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [] sPost
      executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [] ix = c' ∧
      IncPoolLive cfg poolKey c' ∧
      incPoolRecord c' poolKey =
        { magic := INC_POOL_MAGIC, cfg := cfg.cfgKey, epoch := epoch,
          epochMintCap := UInt64.ofNat (initPoolCapNat cfg targetKey c epoch),
          totalScore := 0, totalMinted := 0, target := targetKey } ∧
      (∀ k, k ≠ poolKey → c'.accts k = c.accts k) :=
  initPool_of_bundle (initPoolBundle h) (fun _ => rfl) h

end Percolator.Verify.TypedIncInitPoolExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncInitPoolExists."
