import Percolator.Verify.TypedIncStepC1H

/-! # Incentives Safety Step for Op `2` (`SubmitReceipt`) -/

namespace Percolator.Verify.TypedIncStepC1

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncDrainFrame Percolator.Verify.TypedIncStepC1H

theorem op2_submitReceipt_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleSubmitReceipt ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    (∀ chkKey ownerKey, IncChkLive cfg chkKey ownerKey c →
      ReceiptOwnerMatches c chkKey ownerKey → ownerKey ∉ sg →
      (c'.acctOrEmpty chkKey).owner = (c.acctOrEmpty chkKey).owner ∧
      (c'.acctOrEmpty chkKey).data = (c.acctOrEmpty chkKey).data) ∧
    IncPoolFrozen cfg c c' := by
  have hLo : 265 ≤ (serializeTx c metas sg ix cfg.incProg).stackSp.toNat :=
    show 265 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.incProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleSubmitReceipt checkRec checkSized checkPdaKey AccountView.requireNonDup claimOpenSlot at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  rcases v with ⟨n0, a0, ix0, pid0⟩
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen6 : 6 ≤ metas.length := metas_len_ge hB hn hreq_25 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  subst ha0
  have ha1 : target = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : pool = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have ha3 : chk = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
  subst ha3
  have ha4 : receipt = slotOf c metas sg 4 := nextCursor_eq_slot hB h3lt hcursor_3
  subst ha4
  have ha5 : owner = slotOf c metas sg 5 := nextCursor_eq_slot hB h4lt hcursor_4
  subst ha5
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_9
  have hnd3 := nonDup_of_mem_marker hB h3lt hreq_13
  have hnd4 := nonDup_of_mem_marker hB h4lt hreq_17
  have hnd5 := nonDup_of_mem_marker hB h5lt hreq_26
  have hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = EpochPool.size.toNat :=
    slot_size_of_read hB h2lt hnd2 hreq_11
  have hSz3 : (c.acctOrEmpty (metas[3]'h3lt).key).data.size = ReceiptCheckpoint.size.toNat :=
    slot_size_of_read hB h3lt hnd3 hreq_16
  have hSz2N : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 104 := hSz2
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hInfo3 := serializeTx_slot_info c metas sg ix cfg.incProg hB h3lt hnd3
  have hInfo4 := serializeTx_slot_info c metas sg ix cfg.incProg hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix cfg.incProg hB h5lt hnd5
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + EpochPool.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz2 ▸ hInfo2.2.1
  have hHi3 : (slotOf c metas sg 3).toNat + 88 + ReceiptCheckpoint.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz3 ▸ hInfo3.2.1
  have hFr : SymExec.SymFrame
      (fun x => inSpan (AccountView.dataPtr (slotOf c metas sg 3)) ReceiptCheckpoint.size x ∨
        SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + EpochPool.totalScoreOff) 8 x)
      (serializeTx c metas sg ix cfg.incProg) sPost :=
    ⟨fun x hx => hframe.mem x fun hb => hb.elim (fun h1 => hx (Or.inl h1)) (fun hw => hx (Or.inr ?_)),
      hframe.spLe, hframe.slotEq⟩
  · have hSameOf : ∀ k, (metas[2]'h2lt).key ≠ k → (metas[3]'h3lt).key ≠ k →
        ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h2k h3k =>
      commitTx_owner_data_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx => by
        have h2j : 2 ≠ j := fun e => h2k (e ▸ hkj)
        have h3j : 3 ≠ j := fun e => h3k (e ▸ hkj)
        have hx' : SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := hkj ▸ hx
        refine slotBody_eq_of_frame hB hj hndj hFr (fun y hy hW => ?_) x hx'
        rcases hW with hW3 | hW2
        · exact dataSpan_disj_slotBody (pid := cfg.incProg) hB h3lt hj h3j hnd3 hndj hSz3 hy hW3
        · exact dataSpan_disj_slotBody (pid := cfg.incProg) hB h2lt hj h2j hnd2 hndj hSz2 hy
            (field_wspan_in_data (sz := EpochPool.size) hHi2 (by decide) hW2)
    have hCfg' := hSameOf cfg.cfgKey
      (fun e => absurd ((e ▸ hSz2).symm.trans hC.cfgSize) (by decide))
      (fun e => absurd ((e ▸ hSz3).symm.trans hC.cfgSize) (by decide))
    have hMint' := hSameOf cfg.mintKey
      (fun e => absurd ((e ▸ hSz2).symm.trans hC.mintSize) (by decide))
      (fun e => absurd ((e ▸ hSz3).symm.trans hC.mintSize) (by decide))
    have hSz3Post : ((commitTx c metas sg sPost).acctOrEmpty (metas[3]'h3lt).key).data.size = 160 := by
      rcases commitTx_accts_cases c metas sg sPost (metas[3]'h3lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · unfold Chain.acctOrEmpty
        rw [hEq]
        exact hSz3
      · have hj3 : j = 3 := txAccSpecs_nonDup_unique c metas sg hj h3lt hndj hnd3 hkj
        subst hj3
        have hHdr := read_slot_owner_len_of_data_frame hB h3lt hnd3 hFr fun x hx1 hx2 hW => by
          rcases hW with hW3 | hW2
          · exact dataSpan_disj_slotHdr (pid := cfg.incProg) hB h3lt h3lt hnd3 hnd3 hSz3 hx1 hx2 hW3
          · exact dataSpan_disj_slotHdr (pid := cfg.incProg) hB h2lt h3lt hnd2 hnd3 hSz2 hx1 hx2
              (field_wspan_in_data (sz := EpochPool.size) hHi2 (by decide) hW2)
        unfold Chain.acctOrEmpty
        rw [hSlot, readChainAcctFromSlot_size, hHdr.2, hSz3]
        rfl
    have hPool2Eq :
        ((commitTx c metas sg sPost).acctOrEmpty (metas[2]'h2lt).key).owner =
          (c.acctOrEmpty (metas[2]'h2lt).key).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty (metas[2]'h2lt).key).data.size = 104 ∧
        (incPoolRecord (commitTx c metas sg sPost) (metas[2]'h2lt).key).magic =
          (incPoolRecord c (metas[2]'h2lt).key).magic ∧
        (incPoolRecord (commitTx c metas sg sPost) (metas[2]'h2lt).key).cfg =
          (incPoolRecord c (metas[2]'h2lt).key).cfg ∧
        (incPoolRecord (commitTx c metas sg sPost) (metas[2]'h2lt).key).epoch =
          (incPoolRecord c (metas[2]'h2lt).key).epoch ∧
        (incPoolRecord (commitTx c metas sg sPost) (metas[2]'h2lt).key).epochMintCap =
          (incPoolRecord c (metas[2]'h2lt).key).epochMintCap ∧
        (incPoolRecord (commitTx c metas sg sPost) (metas[2]'h2lt).key).totalMinted =
          (incPoolRecord c (metas[2]'h2lt).key).totalMinted := by
      rcases commitTx_accts_cases c metas sg sPost (metas[2]'h2lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · have hAO : (commitTx c metas sg sPost).acctOrEmpty (metas[2]'h2lt).key = c.acctOrEmpty (metas[2]'h2lt).key := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hPR : incPoolRecord (commitTx c metas sg sPost) (metas[2]'h2lt).key =
            incPoolRecord c (metas[2]'h2lt).key := by
          unfold incPoolRecord
          rw [hAO]
        rw [hAO, hPR]
        exact ⟨rfl, hSz2N, rfl, rfl, rfl, rfl, rfl⟩
      · have hj2 : j = 2 := txAccSpecs_nonDup_unique c metas sg hj h2lt hndj hnd2 hkj
        subst hj2
        have hHdr := read_slot_owner_len_of_data_frame hB h2lt hnd2 hFr fun x hx1 hx2 hW => by
          rcases hW with hW3 | hW2
          · exact dataSpan_disj_slotHdr (pid := cfg.incProg) hB h3lt h2lt hnd3 hnd2 hSz3 hx1 hx2 hW3
          · exact dataSpan_disj_slotHdr (pid := cfg.incProg) hB h2lt h2lt hnd2 hnd2 hSz2 hx1 hx2
              (field_wspan_in_data (sz := EpochPool.size) hHi2 (by decide) hW2)
        have hOwn2 : ((commitTx c metas sg sPost).acctOrEmpty (metas[2]'h2lt).key).owner =
            (c.acctOrEmpty (metas[2]'h2lt).key).owner := by
          unfold Chain.acctOrEmpty
          rw [hSlot]
          exact (readChainAcctFromSlot_owner ..).trans hHdr.1
        have hLen2 : ((commitTx c metas sg sPost).acctOrEmpty (metas[2]'h2lt).key).data.size = 104 := by
          unfold Chain.acctOrEmpty
          rw [hSlot, readChainAcctFromSlot_size, hHdr.2, hSz2]
          rfl
        have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
        have hHi2N : (slotOf c metas sg 2).toNat + 88 + 104 + 10240 < 2 ^ 64 := hHi2
        have hPD2 := dataPtr_toNat_of_lt (a := slotOf c metas sg 2) (by omega)
        have hBytes : ∀ i, i < 104 → (i < 56 ∨ 64 ≤ i) →
            byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[2]'h2lt).key).data i =
              byteArrayRead (c.acctOrEmpty (metas[2]'h2lt).key).data i := fun i hi hOut => by
          unfold Chain.acctOrEmpty
          rw [hSlot, readChainAcctFromSlot_byte sPost (metas[2]'h2lt).key (slotOf c metas sg 2) _ i (by
            rw [hHdr.2, hSz2]
            exact hi)]
          have hI : (UInt64.ofNat i).toNat = i := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hP : (AccountView.dataPtr (slotOf c metas sg 2) + UInt64.ofNat i).toNat =
              (slotOf c metas sg 2).toNat + 88 + i := by
            rw [u64_add_toNat_noWrap (by omega), hPD2, hI]
          have hEqM : sPost.mem (AccountView.dataPtr (slotOf c metas sg 2) + UInt64.ofNat i) =
              (serializeTx c metas sg ix cfg.incProg).mem
                (AccountView.dataPtr (slotOf c metas sg 2) + UInt64.ofNat i) := by
            refine hFr.mem _ fun hBad => hBad.elim (by
              have : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
              rw [this]
              omega) fun hW => ?_
            rcases hW with hW3 | hW2
            · exact dataSpan_disj_slotBody (pid := cfg.incProg) hB h3lt h2lt (by decide) hnd3 hnd2 hSz3
                ⟨by
                  rw [hP]
                  omega, by
                  rw [hP, hSz2N]
                  omega, fun hL => by
                  unfold inSpan at hL
                  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
                  have h8 : (8 : UInt64).toNat = 8 := rfl
                  rw [u64_add_toNat_noWrap (by omega), h72, h8] at hL
                  omega⟩ hW3
            · unfold SymExec.WSpan at hW2
              have h56 : EpochPool.totalScoreOff.toNat = 56 := rfl
              have hOff56 : (AccountView.dataPtr (slotOf c metas sg 2) + EpochPool.totalScoreOff).toNat =
                  (slotOf c metas sg 2).toNat + 88 + 56 := by
                rw [u64_add_toNat_noWrap (by omega), hPD2, h56]
              rw [hP, hOff56] at hW2
              rcases hOut with hLt | hGe
              · rw [Nat.mod_eq_of_lt (by omega)] at hW2
                omega
              · have hEq : (slotOf c metas sg 2).toNat + 88 + i + (2 ^ 64 - ((slotOf c metas sg 2).toNat + 88 + 56)) =
                    (i - 56) + 2 ^ 64 := by omega
                rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hW2
                omega
          rw [hEqM]
          exact hInfo2.2.2.2.2.2.2.2.2.2 i (by omega)
        have hF := pool_nonScore_eq_of_bytes hBytes
        exact ⟨hOwn2, hLen2, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2⟩
    refine ⟨incCfgLive_of_same_accts hC (commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists) hCfg'.1 hCfg'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists) hMint'.1 hMint'.2,
      by
        unfold splMintSupply
        rw [hMint'.2],
      fun k hk => ?_, fun k => ?_, fun chkKey ownerKey hChk hRM hNoSig => ?_, fun k hL => ?_⟩
    · by_cases h2k : (metas[2]'h2lt).key = k
      · subst h2k
        have hPre : IncPoolLive cfg (metas[2]'h2lt).key c :=
          ⟨hPool2Eq.1.symm.trans hk.ownerProg, hSz2N, hPool2Eq.2.2.1.symm.trans hk.magic,
            hPool2Eq.2.2.2.1.symm.trans hk.cfgMatch⟩
        have hS := hPS (metas[2]'h2lt).key hPre
        dsimp only
        rw [hPool2Eq.2.2.2.2.2.2, hPool2Eq.2.2.2.2.2.1, hPool2Eq.2.2.2.2.1]
        exact hS
      · by_cases h3k : (metas[3]'h3lt).key = k
        · exact absurd ((h3k ▸ hSz3Post).symm.trans hk.size) (by decide)
        · have hS := hSameOf k h2k h3k
          have hPre := incPoolLive_of_owner_data hk hS.1.symm hS.2.symm
          simpa only [incPoolRecord, hS.2] using hPS k hPre
    · by_cases h2k : (metas[2]'h2lt).key = k
      · subst h2k
        simp only [livePoolMinted, hPool2Eq.1, hPool2Eq.2.1, hSz2N, hPool2Eq.2.2.1,
          hPool2Eq.2.2.2.1, hPool2Eq.2.2.2.2.2.2]
      · by_cases h3k : (metas[3]'h3lt).key = k
        · subst h3k
          simp only [livePoolMinted]
          rw [ite_eq_right (fun h => absurd (hSz3Post.symm.trans h.2.1) (by decide)),
            ite_eq_right (fun h => absurd (hSz3.symm.trans h.2.1) (by decide))]
        · have hS := hSameOf k h2k h3k
          simp only [livePoolMinted, incPoolRecord, hS.1, hS.2]
          rfl
    · refine hSameOf chkKey (fun e => absurd ((e ▸ hSz2).symm.trans hChk.size) (by decide)) fun e => ?_
      have hRd3 := incChk_pre_read_from_slot (pid := cfg.incProg) hB h3lt hnd3 hSz3
      have hMagNe : (ReceiptCheckpoint.read (serializeTx c metas sg ix cfg.incProg)
          (AccountView.dataPtr (slotOf c metas sg 3))).magic ≠ 0 := by
        rw [hRd3, e, hChk.magic]
        decide
      have hSameRec : readPubkey (serializeTx c metas sg ix cfg.incProg)
          (AccountView.dataPtr (slotOf c metas sg 3) + ReceiptCheckpoint.receiptKeyOff) =
          readPubkey (serializeTx c metas sg ix cfg.incProg) (AccountView.keyPtr (slotOf c metas sg 4)) := by
        rcases hreq_24 with hZ | hAnd
        · exact absurd hZ hMagNe
        · exact hAnd.1.2
      have hRecKey : (incChkRecord c chkKey).receiptKey = (metas[4]'h4lt).key := by
        rw [← e, ← hRd3]
        exact hSameRec.trans hInfo4.2.2.2.1
      have hSig5 : (metas[5]'h5lt).key ∈ sg := hInfo5.2.2.2.2.2.2.2.1.mp hreq_27
      have hOwn5Eq := hreq_28
      have hLen4Eq := hreq_21
      by_cases hV : (serializeTx c metas sg ix cfg.incProg).readU8
          (AccountView.dataPtr (slotOf c metas sg 1) + IncentiveTarget.targetKindOff) = 0
      · simp only [hV, ↓reduceIte] at hOwn5Eq hLen4Eq
        have hSz4 : (c.acctOrEmpty (metas[4]'h4lt).key).data.size = 152 := slot_size_of_read hB h4lt hnd4 hLen4Eq
        have hRd4 : readPubkey (serializeTx c metas sg ix cfg.incProg)
            (AccountView.dataPtr (slotOf c metas sg 4) + 40) =
            byteArrayReadPubkey (c.acctOrEmpty (metas[4]'h4lt).key).data 40 :=
          readPk_slotData_eq (off := 40) hB h4lt hnd4 (by omega)
        have hK5 : (metas[5]'h5lt).key = ownerKey := by
          rw [← hInfo5.2.2.2.1, hOwn5Eq, hRd4, ← hRecKey]
          exact hRM.1 (hRecKey.symm ▸ hSz4)
        exact hNoSig (hK5 ▸ hSig5)
      · simp only [hV, ↓reduceIte] at hOwn5Eq hLen4Eq
        have hSz4 : (c.acctOrEmpty (metas[4]'h4lt).key).data.size = 136 := slot_size_of_read hB h4lt hnd4 hLen4Eq
        have hRd4 : readPubkey (serializeTx c metas sg ix cfg.incProg)
            (AccountView.dataPtr (slotOf c metas sg 4) + 48) =
            byteArrayReadPubkey (c.acctOrEmpty (metas[4]'h4lt).key).data 48 :=
          readPk_slotData_eq (off := 48) hB h4lt hnd4 (by omega)
        have hK5 : (metas[5]'h5lt).key = ownerKey := by
          rw [← hInfo5.2.2.2.1, hOwn5Eq, hRd4, ← hRecKey]
          exact hRM.2 (hRecKey.symm ▸ hSz4)
        exact hNoSig (hK5 ▸ hSig5)
    · by_cases h2k : (metas[2]'h2lt).key = k
      · subst h2k
        exact ⟨⟨hPool2Eq.1.trans hL.ownerProg, hPool2Eq.2.1, hPool2Eq.2.2.1.trans hL.magic,
          hPool2Eq.2.2.2.1.trans hL.cfgMatch⟩, hPool2Eq.2.2.2.2.1, hPool2Eq.2.2.2.2.2.1⟩
      · have hS := hSameOf k h2k (fun e => absurd ((e ▸ hSz3).symm.trans hL.size) (by decide))
        exact incPoolFrozen_at_of_owner_data hL hS.1 hS.2
  · rcases hw with (((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w)
    · exact Or.inl (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi3 (by decide) w)
    · exact Or.inl (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi3 (by decide) w)
    · exact Or.inl (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi3 (by decide) w)
    · exact Or.inl (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi3 (by decide) w)
    · exact Or.inl (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi3 (by decide) w)
    · exact Or.inl (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi3 (by decide) w)
    · exact Or.inl (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi3 (by decide) w)
    · exact Or.inl (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi3 (by decide) w)
    · exact Or.inl (field_wspan_in_data (sz := ReceiptCheckpoint.size) hHi3 (by decide) w)
    · exact Or.inr w

end Percolator.Verify.TypedIncStepC1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepC1."
