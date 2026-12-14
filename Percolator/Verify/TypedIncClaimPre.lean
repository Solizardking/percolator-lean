import Percolator.Verify.TypedIncClaimCore
import Percolator.Verify.TypedIncSubmitPda

/-! # Constructive Preconditions & Prefix Execution for `ClaimEpoch` (Op 3) -/

namespace Percolator.Verify.TypedIncClaimPre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrims
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncSubmitRun Percolator.Verify.TypedIncSubmitPda
open Percolator.Verify.TypedIncClaimCore

theorem checkTokenProg_spl_ok {s : SvmState} {tokProg : AccountView}
    (hK : readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId) :
    LeanSVM.CPI.checkTokenProg tokProg s = .ok () s := by
  unfold LeanSVM.CPI.checkTokenProg
  unfold readPubkey at hK
  have hInj := Pubkey.mk.inj hK
  simp only [LeanSVM.loadU64, LeanSVM.rawLoadU64, u64_add_0,
    Bind.bind, SolanaM.bind,
    hInj.1, hInj.2.1, hInj.2.2.1, hInj.2.2.2, SolanaM.require]
  rfl

private theorem getClockSlot_meta {s s' : SvmState} {v : UInt64}
    (h : getClockSlot s = .ok v s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.cpiBaselineMem = s.cpiBaselineMem ∧
    s'.txDataAllocated = s.txDataAllocated ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold getClockSlot getClock at h
  rw [bind_ok_iff] at h
  rcases h with ⟨p, s1, hAlloc, h2⟩
  rw [bind_ok_iff] at h2
  rcases h2 with ⟨rc, s2, hSys, h3⟩
  rw [bind_ok_iff] at h3
  rcases h3 with ⟨_, s3, hReq, hLoad⟩
  unfold stackAlloc rawStackAlloc at hAlloc
  cases hAlloc
  unfold sysGetClock at hSys
  by_cases hZ : s.stackSp - 40 = 0
  · simp [hZ] at hSys
    rcases hSys with ⟨rfl, rfl⟩
    cases hReq
  · simp [hZ] at hSys
    by_cases hBad : ACC_MEM_LO.toNat ≤ (s.stackSp - 40).toNat ∨ ¬(s.stackSp - 40).toNat % 8 = 0
    · simp [hBad] at hSys
    · simp [hBad] at hSys
      rcases hSys with ⟨rfl, rfl⟩
      cases hReq
      cases hLoad
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mulDiv64_meta {a b d q : UInt64} {s s' : SvmState}
    (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.cpiBaselineMem = s.cpiBaselineMem ∧
    s'.txDataAllocated = s.txDataAllocated ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  rcases MathSpecs.mulDiv64_state_eq a b d q s s' h with rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem requireNonDup_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix pid k) {i : Fin k} (hnd : b.nonDup i = true) (err : UInt64) :
    AccountView.requireNonDup (b.slotPtr i.val) err b.sPre = .ok () b.sPre := by
  unfold AccountView.requireNonDup
  have hMk : b.sPre.mem (b.slotPtr i.val) = ABI.nonDupMarker := (b.slot_info hnd).2.2.1
  rw [bind_ok_iff]
  exact ⟨ABI.nonDupMarker, b.sPre, congrArg (SvmStep.ok · b.sPre) hMk, rfl⟩

theorem claim_prefix_bundle {cfg : IncCfg} {poolKey chkKey ownerKey destTokKey : Pubkey}
    {c : Chain} {payout : UInt64}
    (b : TxSlotBundle c (claimMetas cfg.cfgKey poolKey chkKey ownerKey cfg.mintKey destTokKey
      cfg.incAuthKey splTokenProgId) [ownerKey] claimIx cfg.incProg 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (h : ClaimPre cfg poolKey chkKey ownerKey destTokKey c payout) :
    ∃ sMid,
      claimPrefix ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 7, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, payout,
          AccountView.keyPtr (b.slotPtr 0), cfg.bump) sMid ∧
      MemStackOr b.sPre sMid (fun x => inSpan (b.dataPtr 1) EpochPool.size x ∨
        inSpan (b.dataPtr 2) ReceiptCheckpoint.size x) ∧
      EpochPool.read sMid (b.dataPtr 1) =
        { incPoolRecord c poolKey with totalMinted := (incPoolRecord c poolKey).totalMinted + payout } ∧
      369 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      sMid.cpiHandler = defaultCpiHandler ∧
      sMid.cpiBaselineMem = none ∧ sMid.txDataAllocated = 0 ∧ sMid.linkedCalleeProgs = [] ∧
      sMid.callerProgramId = pubkeyToBytes cfg.incProg ∧
      sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges := by
  let metas := claimMetas cfg.cfgKey poolKey chkKey ownerKey cfg.mintKey destTokKey cfg.incAuthKey splTokenProgId
  have hNext := (nextCursor_chain_ok b).1
  have hW1 : metaIsWritable metas poolKey = true := by simp [metas, claimMetas, mkMetas, metaIsWritable]
  have hW2 : metaIsWritable metas chkKey = true := by simp [metas, claimMetas, mkMetas, metaIsWritable]
  have hCfgR : IncentiveConfig.read b.sPre (b.dataPtr 0) = incCfgRecord c cfg.cfgKey :=
    readStruct b (i := 0) (nd 0) (svm_codec IncentiveConfig) (Nat.le_of_eq h.cfgLive.cfgSize.symm)
  have hPoolR : EpochPool.read b.sPre (b.dataPtr 1) = incPoolRecord c poolKey :=
    readStruct b (i := 1) (nd 1) (svm_codec EpochPool) (Nat.le_of_eq h.poolLive.size.symm)
  have hChkR : ReceiptCheckpoint.read b.sPre (b.dataPtr 2) = incChkRecord c chkKey :=
    readStruct b (i := 2) (nd 2) (svm_codec ReceiptCheckpoint) (Nat.le_of_eq h.chkLive.size.symm)
  have hChk0 := checkRec_bundle b (i := 0) (nd 0) (sz := 208)
    h.cfgLive.cfgOwner h.cfgLive.cfgSize (by decide) h.cfgLive.cfgMagic
  have hChk1 := checkRec_bundle b (i := 1) (nd 1) (sz := EpochPool.size)
    h.poolLive.ownerProg h.poolLive.size (by decide) h.poolLive.magic
  have hChk2 := checkRec_bundle b (i := 2) (nd 2) (sz := ReceiptCheckpoint.size)
    h.chkLive.ownerProg h.chkLive.size (by decide) h.chkLive.magic
  have hSig3 : AccountView.isSigner (b.slotPtr 3) b.sPre = .ok true b.sPre := by
    have hS : AccountView.isSigner (b.slotPtr 3) b.sPre =
        .ok (decide (b.key 3 ∈ ([ownerKey] : List Pubkey))) b.sPre := (slotHeader b (i := 3) (nd 3)).isSigner
    have hK3 : b.key 3 = ownerKey := rfl
    simpa [hK3] using hS
  have hW1Ok : AccountView.isWritable (b.slotPtr 1) b.sPre = .ok true b.sPre :=
    hW1 ▸ (slotHeader b (i := 1) (nd 1)).isWritable
  have hW2Ok : AccountView.isWritable (b.slotPtr 2) b.sPre = .ok true b.sPre :=
    hW2 ▸ (slotHeader b (i := 2) (nd 2)).isWritable
  have hSpPre : b.sPre.stackSp = STACK_MEM_HI := rfl
  obtain ⟨sClk, hClkOk, hSpClk, hClkOut⟩ := getClockSlot_succeeds b.sPre
    (hSpPre ▸ by decide) (hSpPre ▸ by decide) (hSpPre ▸ by decide) (hSpPre ▸ by decide)
  have hClkSp' : sClk.stackSp = STACK_MEM_HI - 40 := by rw [hSpClk, hSpPre]
  have hFrClk : MemStackOr b.sPre sClk (fun _ => False) := fun x hx =>
    hClkOut x fun hIn => hx (Or.inl (by
      unfold inSpan at hIn
      have hSub : (STACK_MEM_HI - 40 : UInt64).toNat + (40 : UInt64).toNat = STACK_MEM_HI.toNat := by decide
      rw [hSpPre] at hIn
      omega))
  have hClkMeta := getClockSlot_meta hClkOk
  have hEpFit : (incPoolRecord c poolKey).epoch.toNat * cfg.epochLenSlots.toNat < 2 ^ 64 := by
    have := h.epOpenFit
    omega
  have hMulEp : checkedMul64 (incPoolRecord c poolKey).epoch cfg.epochLenSlots sClk =
      .ok ((incPoolRecord c poolKey).epoch * cfg.epochLenSlots) sClk := by
    unfold checkedMul64
    by_cases h0 : (incPoolRecord c poolKey).epoch = 0
    · simp [h0]
    · have hPos : 0 < (incPoolRecord c poolKey).epoch.toNat :=
        Nat.pos_of_ne_zero fun z => h0 (UInt64.toNat_inj.mp z)
      have hDiv : (incPoolRecord c poolKey).epoch * cfg.epochLenSlots / (incPoolRecord c poolKey).epoch =
          cfg.epochLenSlots := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_div, MathAuto.toNat_mul_eq hEpFit, Nat.mul_div_cancel_left _ hPos])
      simp [h0, hDiv]
      rfl
  have hESFit : cfg.genesisSlot.toNat + ((incPoolRecord c poolKey).epoch * cfg.epochLenSlots).toNat < 2 ^ 64 := by
    rw [MathAuto.toNat_mul_eq hEpFit]
    have := h.epOpenFit
    omega
  have hEEFit : (cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots).toNat +
      cfg.epochLenSlots.toNat < 2 ^ 64 := by
    rw [MathAuto.toNat_add_eq hESFit, MathAuto.toNat_mul_eq hEpFit]
    have := h.epOpenFit
    omega
  have hCOFit : (cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots + cfg.epochLenSlots).toNat +
      (submitGraceSlots cfg.epochLenSlots).toNat < 2 ^ 64 := by
    rw [MathAuto.toNat_add_eq hEEFit, MathAuto.toNat_add_eq hESFit, MathAuto.toNat_mul_eq hEpFit]
    exact h.epOpenFit
  have hOpen : claimOpenSlot cfg.genesisSlot cfg.epochLenSlots (incPoolRecord c poolKey).epoch sClk =
      .ok (cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots,
        cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots + cfg.epochLenSlots,
        cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots + cfg.epochLenSlots +
          submitGraceSlots cfg.epochLenSlots) sClk := by
    unfold claimOpenSlot
    exact bind_step hMulEp (bind_step (checkedAdd64_ok hESFit)
      (bind_step (checkedAdd64_ok hEEFit) (bind_step (checkedAdd64_ok hCOFit) rfl)))
  have hTotNe : (incPoolRecord c poolKey).totalScore ≠ 0 := fun z => by
    have := h.totalPos
    rw [z] at this
    exact Nat.lt_irrefl 0 this
  obtain ⟨qOut, sM, hMul0, hQEq, -, hStepM, hFrM0, -⟩ :=
    MathSpecs.mulDiv64_succeeds_full (incChkRecord c chkKey).epochScore (incPoolRecord c poolKey).epochMintCap
      (incPoolRecord c poolKey).totalScore sClk hTotNe (by
        unfold floorMulDiv
        rw [h.payoutEq]
        exact payout.toNat_lt) ⟨hClkSp' ▸ by decide, hClkSp' ▸ by decide⟩
  have hQPay : qOut = payout := UInt64.toNat_inj.mp (hQEq.trans h.payoutEq)
  rw [hQPay] at hMul0
  have hMMeta := mulDiv64_meta hMul0
  have hFrM : MemStackOr b.sPre sM (fun _ => False) :=
    memStackOr_trans_same hFrClk fun x hx =>
      hFrM0 x fun hLt => hx (Or.inl hLt)
  have hSpP := dataPtr_spanValid b (i := 1) (nd 1) (sz := EpochPool.size) h.poolLive.size
  have hSpK := dataPtr_spanValid b (i := 2) (nd 2) (sz := ReceiptCheckpoint.size) h.chkLive.size
  have hDPK : spansDisjoint (b.dataPtr 1) EpochPool.size (b.dataPtr 2) ReceiptCheckpoint.size :=
    slots_disjoint
      (slot_data_span (b := b) (i := 1) (nd 1) (w := EpochPool.size) (h.poolLive.size ▸ Nat.le_add_right _ _))
      (slot_data_span (b := b) (i := 2) (nd 2) (w := ReceiptCheckpoint.size) (h.chkLive.size ▸ Nat.le_add_right _ _))
      (by decide) (nd 1) (nd 2)
  obtain ⟨s1, sMid, hWChk, hWPool, hFrMid, hPoolMid, hSpMid, hHandMid, hBaseMid,
      hAllocMid, hLinkMid, hCidMid, hPrivMid⟩ :=
    claim_writes_exec (newMinted := (incPoolRecord c poolKey).totalMinted + payout) hSpP hSpK hDPK hFrM
  have hSpLoM : 369 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSpMid]
    have h1 := hStepM.1
    have h2 := hStepM.2
    have hC : sClk.stackSp.toNat = (STACK_MEM_HI - 40).toNat := congrArg UInt64.toNat hClkSp'
    have hLo : 369 + 8 ≤ (STACK_MEM_HI - 40).toNat := by decide
    have hHi : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hPoolR' : EpochPool.read b.sPre (b.dataPtr (1 : Fin 8).val) = incPoolRecord c poolKey := hPoolR
  refine ⟨sMid, ?_, hFrMid, by
      change EpochPool.read sMid (b.dataPtr (1 : Fin 8).val) = _
      rw [hPoolMid, hPoolR'], hSpLoM.1, hSpLoM.2,
    hHandMid.trans (hMMeta.1.trans hClkMeta.1),
    hBaseMid.trans (hMMeta.2.1.trans hClkMeta.2.1),
    hAllocMid.trans (hMMeta.2.2.1.trans hClkMeta.2.2.1),
    hLinkMid.trans (hMMeta.2.2.2.1.trans hClkMeta.2.2.2.1),
    hCidMid.trans (hMMeta.2.2.2.2.1.trans hClkMeta.2.2.2.2.1),
    hPrivMid.trans (hMMeta.2.2.2.2.2.trans hClkMeta.2.2.2.2.2)⟩
  exact claim_prefix_core (parseIxOnly_ok b)
    (by simp [claimMetas, mkMetas])
    (hNext 0 (by decide)) (hNext 1 (by decide)) (hNext 2 (by decide)) (hNext 3 (by decide))
    (hNext 4 (by decide)) (hNext 5 (by decide)) (hNext 6 (by decide))
    hChk0 hChk1 hChk2
    (requireNonDup_bundle b (nd 3) IErr.badParams) (requireNonDup_bundle b (nd 4) IErr.badParams)
    (requireNonDup_bundle b (nd 5) IErr.badParams) (requireNonDup_bundle b (nd 6) IErr.badParams)
    (requireNonDup_bundle b (nd 7) IErr.badParams)
    hSig3 hW1Ok hW2Ok (checkTokenProg_spl_ok (slotHeader b (i := 7) (nd 7)).key)
    (requirePubkey_ok (((congrArg EpochPool.cfg hPoolR).trans h.poolLive.cfgMatch).trans
      (slotHeader b (i := 0) (nd 0)).key.symm))
    (requirePubkey_ok (((congrArg EpochPool.target hPoolR).trans h.poolTgt).trans
      (congrArg ReceiptCheckpoint.target hChkR).symm))
    (requirePubkey_ok (((congrArg ReceiptCheckpoint.cfg hChkR).trans h.chkLive.cfgMatch).trans
      (slotHeader b (i := 0) (nd 0)).key.symm))
    (requirePubkey_ok (((congrArg ReceiptCheckpoint.owner hChkR).trans h.chkLive.owner).trans
      (slotHeader b (i := 3) (nd 3)).key.symm))
    (requirePubkey_ok (((congrArg IncentiveConfig.mint hCfgR).trans h.cfgLive.cfgMint).trans
      (slotHeader b (i := 4) (nd 4)).key.symm))
    (congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.epoch hPoolR))
    (congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.epochMintCap hPoolR))
    (congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.totalScore hPoolR))
    (congrArg (SvmStep.ok · b.sPre) (congrArg EpochPool.totalMinted hPoolR))
    (congrArg (SvmStep.ok · b.sPre) (congrArg ReceiptCheckpoint.lastEpoch hChkR))
    (congrArg (SvmStep.ok · b.sPre) (congrArg ReceiptCheckpoint.hasClaimed hChkR))
    (congrArg (SvmStep.ok · b.sPre) (congrArg ReceiptCheckpoint.epochScore hChkR))
    (congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.epochLenSlots hCfgR).trans h.cfgLive.cfgEpochLen))
    (congrArg (SvmStep.ok · b.sPre) ((congrArg IncentiveConfig.genesisSlot hCfgR).trans h.cfgLive.cfgGenesis))
    (congrArg (SvmStep.ok · b.sPre) (congrArg IncentiveConfig.terminalEpochMint hCfgR))
    (by
      have hB : b.sPre.readU8 (b.dataPtr 0 + IncentiveConfig.pdaBumpOff) = cfg.bump :=
        (pre_u8_eq b (i := 0) (nd 0) (off := IncentiveConfig.pdaBumpOff) (by
          have hS : (b.acct 0).data.size = 208 := h.cfgLive.cfgSize
          have hOff : IncentiveConfig.pdaBumpOff.toNat = 5 := rfl
          omega)).symm.trans h.cfgLive.cfgBump
      exact congrArg (SvmStep.ok · b.sPre) hB)
    hClkOk hOpen
    (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
      have hGe := h.slotGeOpen
      have hSl : b.sPre.slot = c.slot := rfl
      have hO : (cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots + cfg.epochLenSlots +
          submitGraceSlots cfg.epochLenSlots).toNat =
          cfg.genesisSlot.toNat + (incPoolRecord c poolKey).epoch.toNat * cfg.epochLenSlots.toNat +
          cfg.epochLenSlots.toNat + (submitGraceSlots cfg.epochLenSlots).toNat := by
        rw [MathAuto.toNat_add_eq hCOFit, MathAuto.toNat_add_eq hEEFit, MathAuto.toNat_add_eq hESFit,
          MathAuto.toNat_mul_eq hEpFit]
      rw [hSl]
      omega)))
    (by simp [h.chkEp, h.chkUncl])
    (by simp [UInt64.lt_iff_toNat_lt, h.scorePos, h.totalPos, h.capPos])
    (decide_eq_true (UInt64.le_iff_toNat_le.mpr h.capLeTerm))
    hMul0 (checkedAdd64_ok h.mintedFit)
    (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap h.mintedFit]
      exact h.mintedLeCap)))
    hWChk hWPool

end Percolator.Verify.TypedIncClaimPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimPre."
