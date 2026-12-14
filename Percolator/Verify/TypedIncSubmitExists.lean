import Percolator.Verify.TypedIncSubmitPda

/-! # Constructive `SubmitReceipt` (Op 2) & `IncentivesModule.dispatch` -/

namespace Percolator.Verify.TypedIncSubmitExists

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto Percolator Percolator.IncentivesModule
open Percolator.GovernanceModule Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrims
open Percolator.Verify.TypedGovPdaBuf Percolator.Verify.TypedGovPdaExec Percolator.Verify.TypedGovExecHelp
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncSubmitRun Percolator.Verify.TypedIncSubmitCore
open Percolator.Verify.TypedIncSubmitPda

private theorem submit_of_bundle {cfg : IncCfg} {targetKey poolKey chkKey rcptKey ownerKey : Pubkey}
    {c : Chain} {tBump cBump : UInt8} {delta : UInt64}
    (b : TxSlotBundle c (submitMetas cfg.cfgKey targetKey poolKey chkKey rcptKey ownerKey)
      [ownerKey] (submitIx 0) cfg.incProg 6)
    (nd : ∀ i : Fin 6, b.nonDup i = true)
    (h : SubmitPre cfg targetKey poolKey chkKey rcptKey ownerKey c tBump cBump delta) :
    let metas := submitMetas cfg.cfgKey targetKey poolKey chkKey rcptKey ownerKey
    ∃ sPost,
      handleSubmitReceipt ACC_MEM_LO b.sPre = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      IncPoolLive cfg poolKey c' ∧
      incPoolRecord c' poolKey =
        { incPoolRecord c poolKey with totalScore := (incPoolRecord c poolKey).totalScore + delta } ∧
      IncChkLive cfg chkKey ownerKey c' ∧
      (incChkRecord c' chkKey).lastEpoch = (incPoolRecord c poolKey).epoch ∧
      (incChkRecord c' chkKey).hasClaimed = 0 ∧
      (incChkRecord c' chkKey).epochScore = delta ∧
      (incChkRecord c' chkKey).target = targetKey ∧
      (∀ k, k ≠ poolKey → k ≠ chkKey → c'.accts k = c.accts k) := by
  intro metas
  have hNext := (nextCursor_chain_ok b).1
  have hW2 : metaIsWritable metas poolKey = true := by
    simp [metas, submitMetas, mkMetas, metaIsWritable]
  have hW3 : metaIsWritable metas chkKey = true := by
    simp [metas, submitMetas, mkMetas, metaIsWritable]
  have hCfgR := readStruct b (i := 0) (nd 0) (svm_codec IncentiveConfig) (Nat.le_of_eq h.cfgLive.cfgSize.symm)
  have hTgtR := readStruct b (i := 1) (nd 1) (svm_codec IncentiveTarget) (Nat.le_of_eq h.tgtSz.symm)
  have hPoolR := readStruct b (i := 2) (nd 2) (svm_codec EpochPool) (Nat.le_of_eq h.poolLive.size.symm)
  have hChkR := readStruct b (i := 3) (nd 3) (svm_codec ReceiptCheckpoint) (Nat.le_of_eq h.chkSz.symm)
  have hChk0 := checkRec_bundle b (i := 0) (nd 0) (sz := 208)
    h.cfgLive.cfgOwner h.cfgLive.cfgSize (by decide) h.cfgLive.cfgMagic
  have hChk1 := checkRec_bundle b (i := 1) (nd 1) (sz := IncentiveTarget.size) h.tgtOwn h.tgtSz (by decide) h.tgtMag
  have hChk2 := checkRec_bundle b (i := 2) (nd 2) (sz := EpochPool.size)
    h.poolLive.ownerProg h.poolLive.size (by decide) h.poolLive.magic
  have hChk3 := checkSized_bundle b (i := 3) (nd 3) (sz := 160) hW3 h.chkOwn h.chkSz
  have hNd4 : AccountView.requireNonDup (b.slotPtr 4) IErr.receiptBad b.sPre = .ok () b.sPre := by
    unfold AccountView.requireNonDup
    have hMk : b.sPre.mem (b.slotPtr 4) = ABI.nonDupMarker := (b.slot_info (nd 4)).2.2.1
    rw [bind_ok_iff]
    exact ⟨ABI.nonDupMarker, b.sPre, congrArg (SvmStep.ok · b.sPre) hMk, rfl⟩
  have hNd5 : AccountView.requireNonDup (b.slotPtr 5) IErr.notOwner b.sPre = .ok () b.sPre := by
    unfold AccountView.requireNonDup
    have hMk : b.sPre.mem (b.slotPtr 5) = ABI.nonDupMarker := (b.slot_info (nd 5)).2.2.1
    rw [bind_ok_iff]
    exact ⟨ABI.nonDupMarker, b.sPre, congrArg (SvmStep.ok · b.sPre) hMk, rfl⟩
  have hW2Ok : AccountView.isWritable (b.slotPtr 2) b.sPre = .ok true b.sPre :=
    hW2 ▸ (slotHeader b (i := 2) (nd 2)).isWritable
  have hSig5 : AccountView.isSigner (b.slotPtr 5) b.sPre = .ok true b.sPre := by
    have hS : AccountView.isSigner (b.slotPtr 5) b.sPre =
        .ok (decide (b.key 5 ∈ ([ownerKey] : List Pubkey))) b.sPre := (slotHeader b (i := 5) (nd 5)).isSigner
    have hK5 : b.key 5 = ownerKey := rfl
    simpa [hK5] using hS
  have hROwn : pubkeyEq (AccountView.ownerPtr (b.slotPtr 4))
      (b.dataPtr 1 + IncentiveTarget.receiptProgramOff) b.sPre = .ok true b.sPre :=
    (pubkeyEq_ok_iff _ _ true b.sPre b.sPre).2 ⟨(decide_eq_true
      (((slotHeader b (i := 4) (nd 4)).owner).trans
        (h.rcptOwn.trans (congrArg IncentiveTarget.receiptProgram hTgtR).symm))).symm, rfl⟩
  have hSp4 := dataPtr_spanValid b (i := 4) (nd 4) (sz := 152) h.rcptSz
  have hRMag : loadU32 (b.dataPtr 4) 0 b.sPre = .ok VAULT_RECEIPT_MAGIC b.sPre := by
    have hEq := (pre_u32_eq b (i := 4) (nd 4) (off := 0) (h.rcptSz ▸ by decide)).symm
    exact congrArg (SvmStep.ok · b.sPre) (hEq.trans h.rcptMag)
  have hRTgt : pubkeyEq (b.dataPtr 4 + 8) (b.dataPtr 1 + IncentiveTarget.targetKeyOff) b.sPre = .ok true b.sPre := by
    have hEq := (pre_pubkey_eq b (i := 4) (nd 4) (off := 8) (h.rcptSz ▸ by decide)).symm
    exact (pubkeyEq_ok_iff _ _ true b.sPre b.sPre).2 ⟨(decide_eq_true
      (hEq.trans (h.rcptTgt.trans (congrArg IncentiveTarget.targetKey hTgtR).symm))).symm, rfl⟩
  have hROwnEq : pubkeyEq (AccountView.keyPtr (b.slotPtr 5)) (b.dataPtr 4 + 40) b.sPre = .ok true b.sPre := by
    have hEq := (pre_pubkey_eq b (i := 4) (nd 4) (off := 40) (h.rcptSz ▸ by decide)).symm
    exact (pubkeyEq_ok_iff _ _ true b.sPre b.sPre).2 ⟨(decide_eq_true
      (((slotHeader b (i := 5) (nd 5)).key).trans (h.rcptOwner.symm.trans hEq.symm))).symm, rfl⟩
  have hSh := congrArg (SvmStep.ok · b.sPre)
    (pre_u64_eq b (i := 4) (nd 4) (off := 72) (h.rcptSz ▸ by decide)).symm
  have hPend := congrArg (SvmStep.ok · b.sPre)
    (pre_u64_eq b (i := 4) (nd 4) (off := 88) (h.rcptSz ▸ by decide)).symm
  have hStS := congrArg (SvmStep.ok · b.sPre)
    (pre_u64_eq b (i := 4) (nd 4) (off := 104) (h.rcptSz ▸ by decide)).symm
  have hRqS := congrArg (SvmStep.ok · b.sPre)
    (pre_u64_eq b (i := 4) (nd 4) (off := 112) (h.rcptSz ▸ by decide)).symm
  have hRLen : AccountView.dataLen (b.slotPtr 4) b.sPre = .ok 152 b.sPre := by
    have hL : AccountView.dataLen (b.slotPtr 4) b.sPre =
        .ok (UInt64.ofNat (b.acct 4).data.size) b.sPre := (slotHeader b (i := 4) (nd 4)).dataLen
    have hSz : (b.acct 4).data.size = 152 := h.rcptSz
    simpa [hSz] using hL
  have hK0 := keyPtr_bounds b (i := 0) (nd 0)
  have hK1 := keyPtr_bounds b (i := 1) (nd 1)
  have hK4 := keyPtr_bounds b (i := 4) (nd 4)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨sPda1, sPda2, sClk, sM1, hPda1Ok, hPda2Ok, hClkOk, hOpen, hBefore, hMul, hFrPre⟩ :=
    submit_pda_clk_mul b nd h
  have hSpP := dataPtr_spanValid b (i := 2) (nd 2) (sz := EpochPool.size) h.poolLive.size
  have hSpK := dataPtr_spanValid b (i := 3) (nd 3) (sz := ReceiptCheckpoint.size) h.chkSz
  have hSp3 := slot_data_span (b := b) (i := 3) (nd 3) (w := ReceiptCheckpoint.size) (h.chkSz ▸ Nat.le_add_right _ _)
  have hDPK : spansDisjoint (b.dataPtr 2) EpochPool.size (b.dataPtr 3) ReceiptCheckpoint.size :=
    slots_disjoint
      (slot_data_span (b := b) (i := 2) (nd 2) (w := EpochPool.size) (h.poolLive.size ▸ Nat.le_add_right _ _))
      hSp3 (by decide) (nd 2) (nd 3)
  have hDisjKKey : ∀ i : Fin 6, i ≠ 3 →
      spansDisjoint (b.dataPtr 3) ReceiptCheckpoint.size (AccountView.keyPtr (b.slotPtr i.val)) 32 := fun i hi =>
    slots_disjoint hSp3
      (slot_subspan (b := b) (i := i) (off := ABI.accKeyOffset) (w := 32) (nd i) (by
        unfold slotSize
        have : ABI.accKeyOffset.toNat = 8 := rfl
        have : (32 : UInt64).toNat = 32 := rfl
        omega)) (by omega) (nd 3) (nd i)
  have hR4Off40 : b.dataPtr 4 + 40 = b.slotPtr 4 + (88 + 40) :=
    u64_add_assoc (b.slotPtr 4) 88 40
  have hDisjKR4 : spansDisjoint (b.dataPtr 3) ReceiptCheckpoint.size (b.dataPtr 4 + 40) 32 := by
    rw [hR4Off40]
    exact slots_disjoint
      (slot_data_span (b := b) (i := 3) (nd 3) (w := ReceiptCheckpoint.size) (h.chkSz ▸ Nat.le_add_right _ _))
      (slot_subspan (b := b) (i := 4) (off := 88 + 40) (w := 32) (nd 4) (by
        unfold slotSize
        have : (88 + 40 : UInt64).toNat = 128 := rfl
        have : (32 : UInt64).toNat = 32 := rfl
        have hSz4 : (b.acct 4).data.size = 152 := h.rcptSz
        omega)) (by decide) (nd 3) (nd 4)
  have hR4B : STACK_MEM_HI.toNat ≤ (b.dataPtr 4 + 40).toNat ∧ (b.dataPtr 4 + 40).toNat + 32 ≤ 2 ^ 64 := by
    have hNW4 := hSp4.field_noWrap (off := 40) (w := 32) (by decide)
    have hEq4 : (b.dataPtr 4 + 40).toNat = (b.dataPtr (4 : Fin 6).val).toNat + (40 : UInt64).toNat := hNW4.1
    exact ⟨by
      have := hSp4.1
      omega, hNW4.2.1⟩
  have hKeepM1 : ∀ {p : UInt64} {v : Pubkey}, STACK_MEM_HI.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      readPubkey b.sPre p = v → readPubkey sM1 p = v := fun hLo hFit hEq =>
    (readPubkey_eq_of_mem_agree hFit fun x hx => hFrPre x fun hBad => hBad.elim
      (fun hLt => by
        unfold inSpanNat at hx
        omega) False.elim).trans hEq
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, sPost, hW1, hW2', hW3', hW4, hW5, hW6, hW7, hW8, hW9, hW10,
      hFrPost, hPoolPost, hChkPost⟩ :=
    submit_writes_exec hSpP hSpK hDPK (hDisjKKey 0 (by decide)) (hDisjKKey 1 (by decide))
      (hDisjKKey 4 (by decide)) hDisjKR4
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hR4B.1 hR4B.2
      (hKeepM1 (by omega) (by omega) (slotHeader b (i := 0) (nd 0)).key)
      (hKeepM1 (by omega) (by omega) (slotHeader b (i := 1) (nd 1)).key)
      (hKeepM1 (by omega) (by omega) (slotHeader b (i := 4) (nd 4)).key)
      (hKeepM1 hR4B.1 hR4B.2
        ((pre_pubkey_eq b (i := 4) (nd 4) (off := 40) (h.rcptSz ▸ by decide)).symm.trans h.rcptOwner))
      hFrPre
  have hK0 := (slotHeader b (i := 0) (nd 0)).key.symm
  have hK1 := (slotHeader b (i := 1) (nd 1)).key.symm
  have hAdd0 : checkedAdd64 0 delta sM1 = .ok delta sM1 := by
    simpa [checkedAdd64] using checkedAdd64_ok (s := sM1) (a := 0) (b := delta) (by simpa using delta.toNat_lt)
  have hRun : handleSubmitReceipt ACC_MEM_LO b.sPre = .ok () sPost :=
    submit_step_core (parseIxOnly_ok b)
      (by
        simp [submitMetas, mkMetas, ixSlice, submitIx]
        decide)
      (hNext 0 (by decide)) (hNext 1 (by decide)) (hNext 2 (by decide)) (hNext 3 (by decide))
      hChk0 hChk1 hChk2 hChk3 hNd4 hW2Ok
      (requirePubkey_ok (((congrArg IncentiveTarget.cfg hTgtR).trans h.tgtCfg).trans hK0))
      (requirePubkey_ok (((congrArg EpochPool.cfg hPoolR).trans h.poolLive.cfgMatch).trans hK0))
      (requirePubkey_ok (((congrArg EpochPool.target hPoolR).trans h.poolTgt).trans hK1))
      hROwn (congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveTarget.targetKind hTgtR).trans h.tgtKind0))
      hRLen hRMag hRTgt hSh hPend hStS hRqS
      (congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.epochLenSlots hCfgR).trans h.cfgLive.cfgEpochLen))
      (congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.genesisSlot hCfgR).trans h.cfgLive.cfgGenesis))
      (congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.epoch hPoolR))
      (congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.totalScore hPoolR))
      (congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.epochMintCap hPoolR))
      (congrArg (SvmStep.ok · b.sPre) ((congrArg ReceiptCheckpoint.magic hChkR).trans h.chkFresh))
      (congrArg (SvmStep.ok · b.sPre) (congrArg ReceiptCheckpoint.lastEpoch hChkR))
      (congrArg (SvmStep.ok · b.sPre) (congrArg ReceiptCheckpoint.lastCountedSlot hChkR))
      (congrArg (SvmStep.ok · b.sPre) (congrArg ReceiptCheckpoint.epochScore hChkR))
      (congrArg (SvmStep.ok · b.sPre) (congrArg ReceiptCheckpoint.hasClaimed hChkR))
      (congrArg (SvmStep.ok · b.sPre) (readIxByte b (off := 1) (by decide)))
      ((pubkeyEq_ok_iff _ _ _ b.sPre b.sPre).2 ⟨rfl, rfl⟩)
      ((pubkeyEq_ok_iff _ _ _ b.sPre b.sPre).2 ⟨rfl, rfl⟩)
      ((pubkeyEq_ok_iff _ _ _ b.sPre b.sPre).2 ⟨rfl, rfl⟩)
      (by simp [submitMetas, mkMetas]) (hNext 4 (by decide)) hNd5 hSig5 hROwnEq
      hPda1Ok hPda2Ok hClkOk hOpen
      (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.epochLenPos)) hBefore
      (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.poolCapPos))
      hMul hAdd0 (checkedAdd64_ok h.totalFit) hW1 hW2' hW3' hW4 hW5 hW6 hW7 hW8 hW9 hW10
  have hDisp : IncentivesModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost := by
    have hTag : b.sPre.readU8 ((ixSlice b).ptr + 0) = 2 := by
      have h0 := readIxByte b (off := 0) (by decide)
      have hB : byteArrayRead (submitIx 0) 0 = 2 := by decide
      simpa [u64_add_0, hB] using h0
    unfold IncentivesModule.dispatch
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by
      simp [ixSlice, submitIx]
      decide)
    apply bind_step (show loadU8 (ixSlice b).ptr 0 b.sPre = .ok 2 b.sPre from congrArg (SvmStep.ok · b.sPre) hTag)
    exact hRun
  have hFrDirty : MemStackOr b.sPre sPost (b.inDirtyDataSlots [2, 3]) :=
    hFrPost.weaken fun x hx => by
      rcases hx with h2 | h3
      · exact ⟨2, by decide, nd 2, dirty_inSlot b (i := 2) (nd 2) (off := 0) (w := EpochPool.size)
          (by
            change 0 + EpochPool.size.toNat ≤ (c.acctOrEmpty poolKey).data.size
            have hEpSz : EpochPool.size.toNat = 104 := rfl
            rw [h.poolLive.size, hEpSz]
            omega) (by simpa [u64_add_0] using h2)⟩
      · exact ⟨3, by decide, nd 3, dirty_inSlot b (i := 3) (nd 3) (off := 0) (w := ReceiptCheckpoint.size)
          (by
            change 0 + ReceiptCheckpoint.size.toNat ≤ (c.acctOrEmpty chkKey).data.size
            rw [h.chkSz]
            omega) (by simpa [u64_add_0] using h3)⟩
  obtain ⟨pOld, hpOld⟩ := Option.isSome_iff_exists.mp h.poolEx
  obtain ⟨kOld, hkOld⟩ := Option.isSome_iff_exists.mp h.chkEx
  obtain ⟨-, hPOwn', hPSz', hPRec'⟩ :=
    commitTx_struct_readback b hFrDirty (i := 2) (nd 2) hpOld hW2 (svm_codec EpochPool)
      (by
        have hEpSz : EpochPool.size.toNat = 104 := rfl
        rw [hEpSz]
        simpa [Chain.acctOrEmpty, hpOld] using h.poolLive.size)
  obtain ⟨-, hKOwn', hKSz', hKRec'⟩ :=
    commitTx_struct_readback b hFrDirty (i := 3) (nd 3) hkOld hW3 (svm_codec ReceiptCheckpoint)
      (by simpa [Chain.acctOrEmpty, hkOld] using h.chkSz)
  have hPRecFinal : incPoolRecord (commitTx c metas [ownerKey] sPost) poolKey =
      { incPoolRecord c poolKey with totalScore := (incPoolRecord c poolKey).totalScore + delta } := by
    refine hPRec'.trans (hPoolPost.trans ?_)
    have hP0 : EpochPool.read b.sPre (b.dataPtr (2 : Fin 6).val) = incPoolRecord c poolKey := hPoolR
    simp only [hP0]
    rfl
  have hKRecFinal : incChkRecord (commitTx c metas [ownerKey] sPost) chkKey =
      { magic := INC_CHK_MAGIC, hasClaimed := 0, cfg := cfg.cfgKey, target := targetKey,
        receiptKey := rcptKey, owner := ownerKey, lastEpoch := (incPoolRecord c poolKey).epoch,
        lastCountedSlot := if delta > 0 then
          maxU64 (minU64 c.slot (cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots +
            cfg.epochLenSlots)) 0 else 0,
        epochScore := delta } :=
    hKRec'.trans hChkPost
  refine ⟨sPost, hRun, hDisp,
    ⟨hPOwn'.trans (by simpa [Chain.acctOrEmpty, hpOld] using h.poolLive.ownerProg),
      hPSz'.trans (by simpa [Chain.acctOrEmpty, hpOld] using h.poolLive.size),
      by
        rw [hPRecFinal]
        exact h.poolLive.magic,
      by
        rw [hPRecFinal]
        exact h.poolLive.cfgMatch⟩,
    hPRecFinal,
    ⟨hKOwn'.trans (by simpa [Chain.acctOrEmpty, hkOld] using h.chkOwn),
      hKSz'.trans (by
        have hChkSz : ReceiptCheckpoint.size.toNat = 160 := rfl
        rw [← hChkSz]
        simpa [Chain.acctOrEmpty, hkOld] using h.chkSz),
      by rw [hKRecFinal], by rw [hKRecFinal], by rw [hKRecFinal]⟩,
    by rw [hKRecFinal], by rw [hKRecFinal], by rw [hKRecFinal], by rw [hKRecFinal], ?_⟩
  intro k hkp hkk
  refine commitTx_clean_of_dataWrites b hFrDirty ?_ ?_
  · intro i _ hki hIn
    rcases (by simpa using hIn : i.val = 2 ∨ i.val = 3) with h2 | h3
    · exact hkp (hki.symm.trans (by
        have : i = 2 := Fin.ext h2
        subst this
        rfl))
    · exact hkk (hki.symm.trans (by
        have : i = 3 := Fin.ext h3
        subst this
        rfl))
  · intro _
    unfold metaIsWritable submitMetas mkMetas
    simp [Ne.symm hkp, Ne.symm hkk]

/-- **Constructive `SubmitReceipt` (op 2)**: executes compiled `handleSubmitReceipt` and
    `IncentivesModule.dispatch` on a fresh vault receipt (`kind = 0`). -/
theorem inc_dispatch_submitReceipt_exists {cfg : IncCfg}
    {targetKey poolKey chkKey rcptKey ownerKey : Pubkey} {c : Chain}
    {tBump cBump : UInt8} {delta : UInt64}
    (h : SubmitPre cfg targetKey poolKey chkKey rcptKey ownerKey c tBump cBump delta) :
    let metas := submitMetas cfg.cfgKey targetKey poolKey chkKey rcptKey ownerKey
    let s0 := serializeTx c metas [ownerKey] (submitIx 0) cfg.incProg
    ∃ sPost,
      handleSubmitReceipt ACC_MEM_LO s0 = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      IncPoolLive cfg poolKey c' ∧
      incPoolRecord c' poolKey =
        { incPoolRecord c poolKey with totalScore := (incPoolRecord c poolKey).totalScore + delta } ∧
      IncChkLive cfg chkKey ownerKey c' ∧
      (incChkRecord c' chkKey).lastEpoch = (incPoolRecord c poolKey).epoch ∧
      (incChkRecord c' chkKey).hasClaimed = 0 ∧
      (incChkRecord c' chkKey).epochScore = delta ∧
      (incChkRecord c' chkKey).target = targetKey ∧
      (∀ k, k ≠ poolKey → k ≠ chkKey → c'.accts k = c.accts k) :=
  submit_of_bundle (submitBundle h) (fun _ => rfl) h

end Percolator.Verify.TypedIncSubmitExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncSubmitExists."
