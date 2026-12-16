import Percolator.Verify.AbstractGovVaultStepC
import Percolator.Verify.AbstractIncMintCpi
import Percolator.Verify.AbstractIncStepBase

/-! # `ClaimEpoch` (Op 3) Prefix State Spec & Disjointness Helpers -/

namespace Percolator.Verify.AbstractIncStepOp3Pre

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncDrainFrame Percolator.Verify.AbstractIncMintCpiH
open Percolator.Verify.AbstractIncStepBase

private def KeepMeta {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' →
    s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.callerSlotPrivileges = s.callerSlotPrivileges

private theorem keepMeta_ofPure {α : Type} {m : SolanaM α} (h : PureM m) : KeepMeta m := by
  intro s a s' hm
  have h2 : s' = s := h s a s' hm
  rw [h2]
  exact ⟨rfl, rfl, rfl⟩

private theorem keepMeta_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : KeepMeta m) (hf : ∀ a, KeepMeta (f a)) : KeepMeta (m >>= f) := fun s b s' hOk => by
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp hOk
  exact ⟨((hf a s1 b s' h2).1).trans (hm s a s1 h1).1,
    ((hf a s1 b s' h2).2.1).trans (hm s a s1 h1).2.1,
    ((hf a s1 b s' h2).2.2).trans (hm s a s1 h1).2.2⟩

private theorem keepMeta_getClockSlot : KeepMeta getClockSlot := fun s0 v s1 h => by
  unfold getClockSlot stackAlloc rawStackAlloc getClock sysGetClock SolanaM.require rawLoadU64 at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨a, sa, ha, b, sb, hb, _, sc, hc, hLast⟩
  cases ha
  cases hLast
  split at hb
  · cases hb
    split at hc
    · cases hc
      exact ⟨rfl, rfl, rfl⟩
    · cases hc
  · split at hb
    · cases hb
    · cases hb
      split at hc
      · cases hc
        exact ⟨rfl, rfl, rfl⟩
      · cases hc

private theorem pureM_checkRec (acc : AccountView) (progId : Ptr) (sz : UInt64) (magic : UInt32) :
    PureM (checkRec acc progId sz magic) := by
  unfold checkRec
  exact PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.pubkeyEq _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.dataLen _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _

private theorem keepMeta_mulDiv64 (a b d : UInt64) : KeepMeta (Math.mulDiv64 a b d) := fun s q s' h => by
  rcases MathSpecs.mulDiv64_state_eq a b d q s s' h with rfl | rfl
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem pureM_claimOpenSlot (g l e : UInt64) : PureM (claimOpenSlot g l e) := by
  unfold claimOpenSlot
  exact PureM.bind (PureM.checkedMul64 _ _) fun _ => PureM.bind (PureM.checkedAdd64 _ _) fun _ =>
    PureM.bind (PureM.checkedAdd64 _ _) fun _ => PureM.bind (PureM.checkedAdd64 _ _) fun _ => PureM.pure _

private theorem keepMeta_storeU8 (p off : Ptr) (v : UInt8) : KeepMeta (storeU8 p off v) := by
  intro s a s' h
  have h₁ : s'.cpiHandler = s.cpiHandler := by
    cases h
    rfl
  have h₂ : s'.callerProgramId = s.callerProgramId := by
    cases h
    rfl
  have h₃ : s'.callerSlotPrivileges = s.callerSlotPrivileges := by
    cases h
    rfl
  exact ⟨h₁, h₂, h₃⟩

private theorem keepMeta_storeU64 (p off : Ptr) (v : UInt64) : KeepMeta (storeU64 p off v) := fun _ _ _ h => by
  unfold storeU64 rawStoreU64 at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

private theorem kmP {α β : Type} {m : SolanaM α} (hm : PureM m) {f : α → SolanaM β}
    (hf : ∀ a, KeepMeta (f a)) : KeepMeta (m >>= f) :=
  keepMeta_bind (keepMeta_ofPure hm) hf

theorem claimPrefix_keepMeta (input : Ptr) : KeepMeta (claimPrefix input) := by
  unfold claimPrefix EpochPool.require_cfg EpochPool.require_target ReceiptCheckpoint.require_cfg
    ReceiptCheckpoint.require_owner IncentiveConfig.require_mint EpochPool.get_epoch EpochPool.get_epochMintCap
    EpochPool.get_totalScore EpochPool.get_totalMinted ReceiptCheckpoint.get_lastEpoch ReceiptCheckpoint.get_hasClaimed
    ReceiptCheckpoint.get_epochScore IncentiveConfig.get_epochLenSlots IncentiveConfig.get_genesisSlot
    IncentiveConfig.get_terminalEpochMint IncentiveConfig.get_pdaBump ReceiptCheckpoint.set_hasClaimed
    EpochPool.set_totalMinted
  refine kmP (PureM.parseIxOnly _) fun _ => kmP (PureM.require _ _) fun _ => kmP (PureM.nextCursor _) fun _ =>
    kmP (PureM.nextCursor _) fun _ => kmP (PureM.nextCursor _) fun _ => kmP (PureM.nextCursor _) fun _ =>
    kmP (PureM.nextCursor _) fun _ => kmP (PureM.nextCursor _) fun _ => kmP (PureM.nextCursor _) fun _ =>
    kmP (pureM_checkRec _ _ _ _) fun _ => kmP (pureM_checkRec _ _ _ _) fun _ =>
    kmP (pureM_checkRec _ _ _ _) fun _ => kmP (PureM.requireNonDup _ _) fun _ =>
    kmP (PureM.requireNonDup _ _) fun _ => kmP (PureM.requireNonDup _ _) fun _ =>
    kmP (PureM.requireNonDup _ _) fun _ => kmP (PureM.requireNonDup _ _) fun _ =>
    kmP (PureM.isSigner _) fun _ => kmP (PureM.require _ _) fun _ => kmP (PureM.isWritable _) fun _ =>
    kmP (PureM.require _ _) fun _ => kmP (PureM.isWritable _) fun _ => kmP (PureM.require _ _) fun _ =>
    kmP (PureM.checkTokenProg _) fun _ =>
    kmP (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _) fun _ =>
    kmP (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _) fun _ =>
    kmP (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _) fun _ =>
    kmP (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _) fun _ =>
    kmP (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _) fun _ =>
    kmP (PureM.loadU64 _ _) fun _ => kmP (PureM.loadU64 _ _) fun _ => kmP (PureM.loadU64 _ _) fun _ =>
    kmP (PureM.loadU64 _ _) fun _ => kmP (PureM.loadU64 _ _) fun _ => kmP (PureM.loadU8 _ _) fun _ =>
    kmP (PureM.loadU64 _ _) fun _ => kmP (PureM.loadU64 _ _) fun _ => kmP (PureM.loadU64 _ _) fun _ =>
    kmP (PureM.loadU64 _ _) fun _ => kmP (PureM.loadU8 _ _) fun _ =>
    keepMeta_bind keepMeta_getClockSlot fun _ => kmP (pureM_claimOpenSlot _ _ _) fun _ =>
    kmP (PureM.require _ _) fun _ => kmP (PureM.require _ _) fun _ => kmP (PureM.require _ _) fun _ =>
    kmP (PureM.require _ _) fun _ => keepMeta_bind (keepMeta_mulDiv64 _ _ _) fun _ =>
    kmP (PureM.checkedAdd64 _ _) fun _ => kmP (PureM.require _ _) fun _ =>
    keepMeta_bind (keepMeta_storeU8 _ _ _) fun _ =>
    keepMeta_bind (keepMeta_storeU64 _ _ _) fun _ => keepMeta_ofPure (PureM.pure _)

theorem claimPrefix_spec {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid : SvmState}
    {tokProg mint destTok incAuth : AccountView} {payout : UInt64} {cfgKeyPtr : Ptr} {bump : UInt8}
    (hB : AgaveTxBounds c metas sg ix)
    (hPref : claimPrefix ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) =
      .ok (tokProg, mint, destTok, incAuth, payout, cfgKeyPtr, bump) mid) :
    ∃ (hLen8 : 8 ≤ metas.length),
      let h0lt : 0 < metas.length := by omega
      let h1lt : 1 < metas.length := by omega
      let h2lt : 2 < metas.length := by omega
      let h3lt : 3 < metas.length := by omega
      let h4lt : 4 < metas.length := by omega
      let h5lt : 5 < metas.length := by omega
      let h6lt : 6 < metas.length := by omega
      let h7lt : 7 < metas.length := by omega
      tokProg = slotOf c metas sg 7 ∧ mint = slotOf c metas sg 4 ∧
      destTok = slotOf c metas sg 5 ∧ incAuth = slotOf c metas sg 6 ∧
      cfgKeyPtr = AccountView.keyPtr (slotOf c metas sg 0) ∧
      ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ h4lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ h5lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[6]'((txAccSpecs_length c metas sg).symm ▸ h6lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[7]'((txAccSpecs_length c metas sg).symm ▸ h7lt)).isDup = false ∧
      (c.acctOrEmpty (metas[0]'h0lt).key).owner = cfg.incProg ∧
      (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 ∧
      (incCfgRecord c (metas[0]'h0lt).key).pdaBump = bump ∧
      (incCfgRecord c (metas[0]'h0lt).key).mint = (metas[4]'h4lt).key ∧
      (c.acctOrEmpty (metas[1]'h1lt).key).owner = cfg.incProg ∧
      (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 104 ∧
      (incPoolRecord c (metas[1]'h1lt).key).magic = INC_POOL_MAGIC ∧
      (incPoolRecord c (metas[1]'h1lt).key).cfg = (metas[0]'h0lt).key ∧
      (incPoolRecord c (metas[1]'h1lt).key).totalMinted.toNat + payout.toNat ≤
        (incPoolRecord c (metas[1]'h1lt).key).epochMintCap.toNat ∧
      (incPoolRecord c (metas[1]'h1lt).key).totalMinted.toNat + payout.toNat < 2 ^ 64 ∧
      (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 160 ∧
      (incChkRecord c (metas[2]'h2lt).key).owner = (metas[3]'h3lt).key ∧
      (metas[3]'h3lt).key ∈ sg ∧
      metaIsWritable metas (metas[1]'h1lt).key = true ∧
      (metas[7]'h7lt).key = splTokenProgId ∧
      mid.cpiHandler = defaultCpiHandler ∧
      mid.callerProgramId = pubkeyToBytes cfg.incProg ∧
      mid.callerSlotPrivileges = (serializeTx c metas sg ix cfg.incProg).callerSlotPrivileges ∧
      368 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      SymExec.SymFrame (fun x =>
        SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + ReceiptCheckpoint.hasClaimedOff) 1 x ∨
        SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 1) + EpochPool.totalMintedOff) 8 x)
        (serializeTx c metas sg ix cfg.incProg) mid := by
  have hMeta := claimPrefix_keepMeta ACC_MEM_LO _ _ _ hPref
  have hLo : 416 ≤ (serializeTx c metas sg ix cfg.incProg).stackSp.toNat :=
    show 416 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.incProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold claimPrefix checkRec AccountView.requireNonDup claimOpenSlot at hPref
  simp only [bind_assoc] at hPref
  svm_symexec hPref
  cases hret
  rcases v with ⟨n0, a0, ix0, pid0⟩
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen8 : 8 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have h6lt : 6 < metas.length := by omega
  have h7lt : 7 < metas.length := by omega
  subst ha0
  cases nextCursor_eq_slot hB h0lt hcursor
  cases nextCursor_eq_slot hB h1lt hcursor_1
  cases nextCursor_eq_slot hB h2lt hcursor_2
  cases nextCursor_eq_slot hB h3lt hcursor_3
  cases nextCursor_eq_slot hB h4lt hcursor_4
  cases nextCursor_eq_slot hB h5lt hcursor_5
  cases nextCursor_eq_slot hB h6lt hcursor_6
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_9
  have hnd3 := nonDup_of_mem_marker hB h3lt hreq_13
  have hnd4 := nonDup_of_mem_marker hB h4lt hreq_14
  have hnd5 := nonDup_of_mem_marker hB h5lt hreq_15
  have hnd6 := nonDup_of_mem_marker hB h6lt hreq_16
  have hnd7 := nonDup_of_mem_marker hB h7lt hreq_17
  have hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 104 := slot_size_of_read hB h1lt hnd1 hreq_7
  have hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 160 := slot_size_of_read hB h2lt hnd2 hreq_11
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hInfo3 := serializeTx_slot_info c metas sg ix cfg.incProg hB h3lt hnd3
  have hInfo4 := serializeTx_slot_info c metas sg ix cfg.incProg hB h4lt hnd4
  have hInfo7 := serializeTx_slot_info c metas sg ix cfg.incProg hB h7lt hnd7
  have hRd0 := incCfg_pre_read_from_slot (pid := cfg.incProg) hB h0lt hnd0 hSz0
  have hRd1 := incPool_pre_read_from_slot (pid := cfg.incProg) hB h1lt hnd1 hSz1
  have hRd2 := incChk_pre_read_from_slot (pid := cfg.incProg) hB h2lt hnd2 hSz2
  have hAddLe : (incPoolRecord c (metas[1]'h1lt).key).totalMinted.toNat + payout.toNat ≤
      (incPoolRecord c (metas[1]'h1lt).key).epochMintCap.toNat := by
    have hLe := UInt64.le_iff_toNat_le.mp hreq_25
    rw [MathAuto.toNat_add_eq hadd_3] at hLe
    exact hRd1 ▸ hLe
  have hAddNW : (incPoolRecord c (metas[1]'h1lt).key).totalMinted.toNat + payout.toNat < 2 ^ 64 := hRd1 ▸ hadd_3
  have hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := hframe.spLe
  refine ⟨hLen8, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6, hnd7,
    hInfo0.2.2.2.2.1.symm.trans (hreq_2.trans hPid), hSz0, hRd0 ▸ rfl, hRd0 ▸ hkey_4.trans hInfo4.2.2.2.1,
    hInfo1.2.2.2.2.1.symm.trans (hreq_6.trans hPid), hSz1,
    hRd1 ▸ by simpa only [EpochPool.read, u64_add_0] using hreq_8,
    hRd1 ▸ hkey.trans hInfo0.2.2.2.1, hAddLe, hAddNW, hSz2, hRd2 ▸ hkey_3.trans hInfo3.2.2.2.1,
    hInfo3.2.2.2.2.2.2.2.1.mp hreq_18, hInfo1.2.2.2.2.2.2.2.2.1.mp hreq_19,
    hInfo7.2.2.2.1.symm.trans htokProg, hMeta.1, hMeta.2.1, hMeta.2.2, by have := hstack.1
                                                                          omega, hSpHi, hframe⟩

theorem slot45_disj_170_253 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {h4lt : 4 < metas.length} {h5lt : 5 < metas.length}
    (hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ h4lt)).isDup = false)
    (hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ h5lt)).isDup = false) :
    spansDisjoint (slotOf c metas sg 4) 170 (slotOf c metas sg 5) 253 := by
  have hInfo4 := serializeTx_slot_info c metas sg ix pid hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix pid hB h5lt hnd5
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSZ : (170 : UInt64).toNat = 170 ∧ (253 : UInt64).toNat = 253 := ⟨rfl, rfl⟩
  unfold spansDisjoint slotOf
  by_cases hle : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4).toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5).toNat
  · exact Or.inl <| Nat.le_of_not_lt fun hgt => inSlotFull_disjoint_of_ne c metas sg ix pid hB
      h4lt h5lt (by decide) hnd4 hnd5 (x := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)
      ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩
  · exact Or.inr <| Nat.le_of_not_lt fun hgt => inSlotFull_disjoint_of_ne c metas sg ix pid hB
      h4lt h5lt (by decide) hnd4 hnd5 (x := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)
      ⟨by omega, by omega⟩ ⟨Nat.le_refl _, by omega⟩

theorem slot12_data_disj {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {h1lt : 1 < metas.length} {h2lt : 2 < metas.length}
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false)
    (hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 104)
    (hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 160) :
    SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) EpochPool.size ∧
    SpanValid (AccountView.dataPtr (slotOf c metas sg 2)) ReceiptCheckpoint.size ∧
    spansDisjoint (AccountView.dataPtr (slotOf c metas sg 2)) ReceiptCheckpoint.size
      (AccountView.dataPtr (slotOf c metas sg 1)) EpochPool.size := by
  have hInfo1 := serializeTx_slot_info c metas sg ix pid hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix pid hB h2lt hnd2
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hS : EpochPool.size.toNat = 104 ∧ ReceiptCheckpoint.size.toNat = 160 := ⟨rfl, rfl⟩
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) (by omega)
  have hPD2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) (by omega)
  unfold spansDisjoint slotOf at *
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  by_cases hle : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2).toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat
  · exact Or.inl <| Nat.le_of_not_lt fun hgt =>
      inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt h2lt (by decide) hnd1 hnd2
        (x := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) ⟨by omega, by omega⟩ ⟨Nat.le_refl _, by omega⟩
  · exact Or.inr <| Nat.le_of_not_lt fun hgt =>
      inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt h2lt (by decide) hnd1 hnd2
        (x := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩

end Percolator.Verify.AbstractIncStepOp3Pre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncStepOp3Pre."
