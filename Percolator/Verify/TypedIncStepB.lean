import Percolator.Verify.TypedGovAllocAllFrame
import Percolator.Verify.TypedIncDrainFrame

/-! # Incentives Safety Step for Op `5` (`AllocRecord`) -/

namespace Percolator.Verify.TypedIncStepB

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovAllocAllFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame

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
    exact (TypedIncMintCpiH.readPk_eq_of_mem_agree (by omega)
      fun x h1 h2 => hMidAbv x (by omega)).trans hsysProg
  obtain ⟨hProgLo, hProgNW, hProgDisj⟩ := parseIxOnly_progId_disj hB hparse
  have hProgVal : readPubkey mid progId = cfg.incProg :=
    (TypedIncMintCpiH.readPk_eq_of_mem_agree (Nat.le_of_lt hProgNW)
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
  have h1NeCfg : (metas[1]'h1lt).key ≠ cfg.cfgKey := fun e =>
    Nat.noConfusion ((e ▸ hSz1).symm.trans hC.cfgSize)
  have h1NeMint : (metas[1]'h1lt).key ≠ cfg.mintKey := fun e =>
    Nat.noConfusion ((e ▸ hSz1).symm.trans hC.mintSize)
  have hCfg' := hSameOf cfg.cfgKey h1NeCfg
  have hMint' := hSameOf cfg.mintKey h1NeMint
  have hNotPool1 : ¬ IncPoolLive cfg (metas[1]'h1lt).key (commitTx c metas sg sPost) := by
    intro hLive
    rcases commitTx_accts_cases c metas sg sPost (metas[1]'h1lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · have hSzP : ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data.size = 0 := by
        unfold Chain.acctOrEmpty
        rw [hEq]
        exact hSz1
      exact Nat.noConfusion (hSzP.symm.trans hLive.size)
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
        rw [hSlot]
        rw [readChainAcctFromSlot_byte sPost (metas[1]'h1lt).key (slotOf c metas sg 1)
          (((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isExecutable != 0) b (by omega)]
        exact hZ b hb (by omega)
      have hRd0 : byteArrayReadU32 ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data 0 = 0 := by
        unfold byteArrayReadU32
        rw [hByte 0 (by decide), hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
        rfl
      have hBad : INC_POOL_MAGIC = 0 := hLive.magic.symm.trans hRd0
      cases hBad
  refine ⟨incCfgLive_of_same_accts hC (commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists) hCfg'.1 hCfg'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists) hMint'.1 hMint'.2,
    by
      unfold splMintSupply
      rw [hMint'.2],
    fun k hk => ?_, fun k => ?_, fun chkKey ownerKey hChk => ?_, fun k hL => ?_⟩
  · by_cases h1k : (metas[1]'h1lt).key = k
    · exact absurd (h1k ▸ hk) hNotPool1
    · have hS := hSameOf k h1k
      have hPre := incPoolLive_of_owner_data hk hS.1.symm hS.2.symm
      simpa only [incPoolRecord, hS.2] using hPS k hPre
  · by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      have hPre0 : ¬ IncPoolLive cfg (metas[1]'h1lt).key c := fun hL =>
        Nat.noConfusion (hSz1.symm.trans hL.size)
      simp only [livePoolMinted]
      rw [ite_eq_right (fun h => absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩ hNotPool1),
        ite_eq_right (fun h => absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩ hPre0)]
    · have hS := hSameOf k h1k
      simp only [livePoolMinted, incPoolRecord, hS.1, hS.2]
      rfl
  · exact hSameOf chkKey (fun e => Nat.noConfusion ((e ▸ hSz1).symm.trans hChk.size))
  · have hEq := hSameOf k (fun e => Nat.noConfusion ((e ▸ hSz1).symm.trans hL.size))
    exact incPoolFrozen_at_of_owner_data hL hEq.1 hEq.2

end Percolator.Verify.TypedIncStepB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepB."
