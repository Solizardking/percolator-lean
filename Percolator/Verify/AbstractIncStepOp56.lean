import Percolator.Verify.TypedGovAllocAllFrame
import Percolator.Verify.AbstractGovVaultStepA1
import Percolator.Verify.AbstractIncStepBase

/-! # Incentives Safety Steps for Ops `5` (`AllocRecord`) and `6` (`CloseReceiptCheckpoint`) -/

namespace Percolator.Verify.AbstractIncStepOp56

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovDrainFrame Percolator.Verify.AbstractGovVaultStepA1
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovAllocAllFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame
open Percolator.Verify.AbstractIncStepBase

private theorem allocRecPrefix_cpiFree (input : Ptr) : CpiHandlerFree (allocRecPrefix input) := by
  unfold allocRecPrefix allocPrefix AccountView.requireNonDup
  cpi_free

theorem op5_allocRecord_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c)
    (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleAllocRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    (∀ chkKey ownerKey, IncChkLive cfg chkKey ownerKey c →
      (c'.acctOrEmpty chkKey).owner = (c.acctOrEmpty chkKey).owner ∧
      (c'.acctOrEmpty chkKey).data = (c.acctOrEmpty chkKey).data) ∧
    IncPoolFrozen cfg c c' := by
  unfold handleAllocRecord at hOk
  obtain ⟨⟨payer, record, sysProg, progId, size, lamports, buf⟩, mid, hPref, hTail⟩ := (bind_ok_iff ..).mp hOk
  have hMidHand : mid.cpiHandler = defaultCpiHandler :=
    cpiHandlerFree_preserves_cpiHandler (allocRecPrefix_cpiFree ACC_MEM_LO) hPref
  have hLo : 616 ≤ (serializeTx c metas sg ix cfg.incProg).stackSp.toNat :=
    show 616 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.incProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold allocRecPrefix allocPrefix AccountView.requireNonDup at hPref
  simp only [bind_assoc] at hPref
  svm_symexec hPref
  rcases v with ⟨n0, a0, ix0, pid0⟩
  rcases Prod.mk.inj hret with ⟨hPayer, hret⟩
  rcases Prod.mk.inj hret with ⟨hRec, hret⟩
  rcases Prod.mk.inj hret with ⟨hSys, hret⟩
  rcases Prod.mk.inj hret with ⟨hPidEq, hret⟩
  rcases Prod.mk.inj hret with ⟨hSzEq, hret⟩
  rcases Prod.mk.inj hret with ⟨hLampEq, hBufEq⟩
  subst hPayer hRec hSys hPidEq hLampEq hBufEq
  have hSzLe : size.toNat ≤ ABI.maxPermittedDataIncrease.toNat := by
    rw [hSzEq]
    split
    · decide
    · split
      · decide
      · split
        · decide
        · decide
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  subst ha0
  have ha1 : record = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : sysProg = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_2
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_3
  have hMidAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      mid.mem x = (serializeTx c metas sg ix cfg.incProg).mem x := fun x hx =>
    hframe.mem x fun hBad => hBad.elim (by
      have hSp : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
      rw [hSp]
      omega) False.elim
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hMidSys : accKey mid (slotOf c metas sg 2) = systemProgId := by
    have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
    have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hK8 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
    exact (AbstractIncMintCpiH.readPk_eq_of_mem_agree (by omega)
      fun x h1 h2 => hMidAbv x (by omega)).trans hsysProg
  obtain ⟨hProgLo, hProgNW, hProgDisj⟩ := parseIxOnly_progId_disj hB hparse
  have hProgVal : readPubkey mid progId = cfg.incProg :=
    (AbstractIncMintCpiH.readPk_eq_of_mem_agree (Nat.le_of_lt hProgNW)
      fun x h1 h2 => hMidAbv x (Nat.le_trans hProgLo h1)).trans hPid
  have hAll := fun j (hj : j < metas.length) hndj =>
    allocTail_slotBody_or_zero (pid := cfg.incProg) hB hWf.incNeSys hSzLe hj hndj hLen3 hnd0 hnd1 hnd2
      hMidAbv hMidHand (by
        have := hstack.1
        omega) (by
        have := hstack.2
        omega) hMidSys hProgLo hProgNW hProgVal
      (fun x h1 h2 => hProgDisj 0 h0lt hnd0 x h1 h2)
      (fun x h1 h2 => hProgDisj 1 h1lt hnd1 x h1 h2) hTail
  have hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 0 := (hAll 1 h1lt hnd1).1
  have hSameOf : ∀ k, (metas[1]'h1lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h1k =>
    commitTx_owner_data_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj =>
      hkj ▸ (hAll j hj hndj).2.1 (fun e => h1k (e ▸ hkj))
  have hCfg' := hSameOf cfg.cfgKey fun e => absurd ((e ▸ hSz1).symm.trans hC.cfgSize) (by decide)
  have hMint' := hSameOf cfg.mintKey fun e => absurd ((e ▸ hSz1).symm.trans hC.mintSize) (by decide)
  have hNotPool1 : ¬ IncPoolLive cfg (metas[1]'h1lt).key (commitTx c metas sg sPost) := by
    intro hLive
    rcases commitTx_accts_cases c metas sg sPost (metas[1]'h1lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · have hBad : ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data.size = 0 := by
        unfold Chain.acctOrEmpty
        rw [hEq]
        exact hSz1
      exact absurd (hBad.symm.trans hLive.size) (by decide)
    · have hj1 : j = 1 := txAccSpecs_nonDup_unique c metas sg hj h1lt hndj hnd1 hkj
      subst hj1
      have hZ := (hAll 1 h1lt hnd1).2.2
      have hDl : (sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset)).toNat = 104 := by
        have hS := hLive.size
        unfold Chain.acctOrEmpty at hS
        rw [hSlot, readChainAcctFromSlot_size] at hS
        exact hS
      have hByte : ∀ b, b < 4 →
          byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data b = 0 := fun b hb => by
        unfold Chain.acctOrEmpty
        rw [hSlot, readChainAcctFromSlot_byte sPost (metas[1]'h1lt).key (slotOf c metas sg 1) _ b (by omega)]
        exact hZ b hb (by omega)
      have hRd0 : byteArrayReadU32 ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data 0 = 0 := by
        unfold byteArrayReadU32
        rw [hByte 0 (by decide), hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
        rfl
      exact absurd (hLive.magic.symm.trans hRd0) (by decide)
  have hS := inc_safety_of_no_pool_change hC hPS hCfg' hMint' fun k hk => hSameOf k fun e => by
    rcases hk with hL | hL
    · exact Nat.noConfusion ((e ▸ hSz1).symm.trans hL.size)
    · exact hNotPool1 (e ▸ hL)
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1,
    fun chkKey ownerKey hChk => hSameOf chkKey fun e => Nat.noConfusion ((e ▸ hSz1).symm.trans hChk.size),
    hS.2.2.2.2⟩

theorem op6_closeChk_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCloseReceiptCheckpoint ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    (∀ chkKey ownerKey, IncChkLive cfg chkKey ownerKey c → ownerKey ∉ sg →
      (c'.acctOrEmpty chkKey).owner = (c.acctOrEmpty chkKey).owner ∧
      (c'.acctOrEmpty chkKey).data = (c.acctOrEmpty chkKey).data) ∧
    IncPoolFrozen cfg c c' := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.incProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.incProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  have hClose : ∀ {sPre : SvmState} (n : UInt64) (a0 chk owner dest : AccountView)
      (ixS : LeanSVM.ByteSlice) (pidPtr : Ptr),
      Input.parseIxOnly ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) =
        .ok (n, a0, ixS, pidPtr) (serializeTx c metas sg ix cfg.incProg) →
      n ≥ 4 →
      AccountView.nextCursor a0 (serializeTx c metas sg ix cfg.incProg) =
        .ok chk (serializeTx c metas sg ix cfg.incProg) →
      AccountView.nextCursor chk (serializeTx c metas sg ix cfg.incProg) =
        .ok owner (serializeTx c metas sg ix cfg.incProg) →
      AccountView.nextCursor owner (serializeTx c metas sg ix cfg.incProg) =
        .ok dest (serializeTx c metas sg ix cfg.incProg) →
      (serializeTx c metas sg ix cfg.incProg).readU8 chk = ABI.nonDupMarker →
      (serializeTx c metas sg ix cfg.incProg).readU64 (chk + ABI.accDataLenOffset) = ReceiptCheckpoint.size →
      (serializeTx c metas sg ix cfg.incProg).readU8 owner = ABI.nonDupMarker →
      (serializeTx c metas sg ix cfg.incProg).readU8 (owner + ABI.accIsSignerOffset) ≠ 0 →
      readPubkey (serializeTx c metas sg ix cfg.incProg) (AccountView.dataPtr chk + ReceiptCheckpoint.ownerOff) =
        readPubkey (serializeTx c metas sg ix cfg.incProg) (AccountView.keyPtr owner) →
      sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      SymExec.SymFrame (fun x => inSpan (AccountView.dataPtr chk) ReceiptCheckpoint.size x)
        (serializeTx c metas sg ix cfg.incProg) sPre →
      (IncentivesModule.resolveDrainDest owner dest 2 IErr.badParams >>= fun target =>
        IncentivesModule.drainClosedAccount chk target) sPre = .ok () sPost →
      let c' := commitTx c metas sg sPost
      IncCfgLive cfg c' ∧ splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
      IncPoolsSafe cfg c' ∧ (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
      (∀ chkKey ownerKey, IncChkLive cfg chkKey ownerKey c → ownerKey ∉ sg →
        (c'.acctOrEmpty chkKey).owner = (c.acctOrEmpty chkKey).owner ∧
        (c'.acctOrEmpty chkKey).data = (c.acctOrEmpty chkKey).data) ∧
      IncPoolFrozen cfg c c' := by
    intro sPre n a0 chk owner dest ixS pidPtr hp hn4 hc0 hc1 hc2 hmk1 hlen1 hmk2 hsig2 hownEq hSpP hFrP hRun
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hp
    subst ha0
    have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hn4 (by decide)
    have h0lt : 0 < metas.length := by omega
    have h1lt : 1 < metas.length := by omega
    have h2lt : 2 < metas.length := by omega
    have h3lt : 3 < metas.length := by omega
    have ha1 : chk = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc0
    subst ha1
    have ha2 : owner = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc1
    subst ha2
    have ha3 : dest = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hc2
    subst ha3
    have hnd1 := nonDup_of_mem_marker hB h1lt hmk1
    have hnd2 := nonDup_of_mem_marker hB h2lt hmk2
    have hSz1 := slot_size_of_read hB h1lt hnd1 hlen1
    have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
    have hSig2 : (metas[2]'h2lt).key ∈ sg := hInfo2.2.2.2.2.2.2.2.1.mp hsig2
    have hChkOwn : (incChkRecord c (metas[1]'h1lt).key).owner = (metas[2]'h2lt).key := by
      rw [← incChk_pre_read_from_slot (pid := cfg.incProg) hB h1lt hnd1 hSz1]
      exact hownEq.trans hInfo2.2.2.2.1
    have hDmk : ∀ d, d < metas.length →
        sPre.mem (slotOf c metas sg d) = (serializeTx c metas sg ix cfg.incProg).mem (slotOf c metas sg d) := by
      intro d hd
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
      have hDle : d ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ (by omega)
      have hLoD : ACC_MEM_LO.toNat ≤ (slotOf c metas sg d).toNat := by
        rw [hv.accPtr_toNat hDle]
        omega
      exact hFrP.mem _ fun hBad => hBad.elim (by omega) fun hW =>
        slot_marker_outside_data (pid := cfg.incProg) hB h1lt hd hnd1 hSz1 hW
    have hFinish : ∀ d (hd : d < metas.length),
        IncentivesModule.drainClosedAccount (slotOf c metas sg 1) (slotOf c metas sg d) sPre = .ok () sPost →
        let c' := commitTx c metas sg sPost
        IncCfgLive cfg c' ∧ splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
        IncPoolsSafe cfg c' ∧ (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
        (∀ chkKey ownerKey, IncChkLive cfg chkKey ownerKey c → ownerKey ∉ sg →
          (c'.acctOrEmpty chkKey).owner = (c.acctOrEmpty chkKey).owner ∧
          (c'.acctOrEmpty chkKey).data = (c.acctOrEmpty chkKey).data) ∧
        IncPoolFrozen cfg c c' := by
      intro d hd hDr
      have hndd := incDrainClosed_nonDup_dest (pid := cfg.incProg) hB hd (hDmk d hd) hDr
      have hSameOf : ∀ k, (metas[1]'h1lt).key ≠ k →
          ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
          ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h1k =>
        commitTx_owner_data_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx =>
          have h1j : 1 ≠ j := fun e => h1k (e ▸ hkj)
          have hx' : SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := hkj ▸ hx
          (incDrainClosed_preserves_slotBody (pid := cfg.incProg) hB h1lt hd hj hnd1 hndd hndj h1j hSpP hDr x hx').trans
            (slotBody_eq_of_frame hB hj hndj hFrP
              (fun y hy hW => dataSpan_disj_slotBody (pid := cfg.incProg) hB h1lt hj h1j hnd1 hndj hSz1 hy hW) x hx')
      have hCfg' := hSameOf cfg.cfgKey (fun e => absurd ((e ▸ hSz1).symm.trans hC.cfgSize) (by decide))
      have hMint' := hSameOf cfg.mintKey (fun e => absurd ((e ▸ hSz1).symm.trans hC.mintSize) (by decide))
      have hDrS := incDrainClosed_self_dead (pid := cfg.incProg) hB h1lt hd hnd1 hSpP (hDmk d hd) hDr
      have hMidLen := read_slot_owner_len_of_data_frame hB h1lt hnd1 hFrP
        fun x hx1 hx2 hW => dataSpan_disj_slotHdr (pid := cfg.incProg) hB h1lt h1lt hnd1 hnd1 hSz1 hx1 hx2 hW
      have hSz1Post : ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data.size = 160 :=
        slot_size_post_of_hdr h1lt hnd1 hSz1 (hDrS.1.trans (hMidLen.2.trans (congrArg UInt64.ofNat hSz1)))
      have hS := inc_safety_of_no_pool_change hC hPS hCfg' hMint' fun k hk => hSameOf k fun e => hk.elim
        (fun hL => absurd ((e ▸ hSz1).symm.trans hL.size) (by decide))
        (fun hL => absurd ((e ▸ hSz1Post).symm.trans hL.size) (by decide))
      exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, fun chkKey ownerKey hChk hNoSig =>
        hSameOf chkKey fun e => hNoSig ((hChk.owner.symm.trans (e ▸ hChkOwn)) ▸ hSig2), hS.2.2.2.2⟩
    unfold IncentivesModule.resolveDrainDest at hRun
    simp only [bind_assoc] at hRun
    svm_symexec +split hRun
    · exact hFinish 3 h3lt hRun
    · exact hFinish 2 h2lt hRun
  unfold handleCloseReceiptCheckpoint checkRec AccountView.requireNonDup claimOpenSlot at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  all_goals
    rcases v with ⟨n0, a0, ix0, pid0⟩
    have hp := parseIxOnly_slot0 hB hparse
    have hL : 4 ≤ metas.length := metas_len_ge hB hp.1 hreq (by decide)
    have h1lt : 1 < metas.length := by omega
    have ha1 : chk = slotOf c metas sg 1 := nextCursor_eq_slot hB (by omega) (hp.2.1 ▸ hcursor)
    have hnd1 := nonDup_of_mem_marker hB h1lt (ha1 ▸ hreq_5)
    have hSz1P : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = ReceiptCheckpoint.size.toNat :=
      slot_size_of_read hB h1lt hnd1 (ha1 ▸ hreq_7)
    have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
    have hHi1 : (chk.toNat + 88 + ReceiptCheckpoint.size.toNat + ABI.maxPermittedDataIncrease.toNat) < 2 ^ 64 := by
      rw [ha1]
      exact hSz1P ▸ hInfo1.2.1
    refine hClose n0 a0 chk owner dest ix0 pid0 hparse hreq hcursor hcursor_1 hcursor_2
      hreq_5 hreq_7 hreq_9 hreq_11 hkey_1 (by
        have := hframe.spLe
        have : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
        omega) ⟨fun x hx => hframe.mem x fun hb => hb.elim (fun h1 => hx (Or.inl h1)) (fun hw => hx (Or.inr ?_)),
        hframe.spLe, hframe.slotEq⟩ hOk
    rcases hw with w | w
    all_goals exact field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi1 (by decide) w

end Percolator.Verify.AbstractIncStepOp56

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncStepOp56."
