import Percolator.Verify.TypedIncClaimOp01Pres
import Percolator.Verify.TypedIncClaimOp5Pres

/-!
# Invariant Preservation for Op 1 (`InitEpochPool`)
-/
namespace Percolator.Verify.TypedIncClaimOp1Pres
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp01Pres Percolator.Verify.TypedIncClaimOp5Pres

private theorem initEpochPool_facts {s sPost : SvmState}
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleInitEpochPool ACC_MEM_LO s = .ok () sPost) :
    ∃ n cfgA ixS pidPtr targetA poolA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok targetA s ∧
      AccountView.nextCursor targetA s = .ok poolA s ∧
      n ≥ 3 ∧ ixS.len ≥ 9 ∧
      s.mem targetA = ABI.nonDupMarker ∧ s.mem poolA = ABI.nonDupMarker ∧
      s.readU64 (poolA + ABI.accDataLenOffset) = EpochPool.size ∧
      s.readU32 (AccountView.dataPtr poolA) = 0 ∧
      AtCanonicalPda s poolA pidPtr TAG_INC_POOL (AccountView.keyPtr targetA) (ixS.ptr + 1) 8 ∧
      (SpanValid (AccountView.dataPtr poolA) EpochPool.size →
        (EpochPool.read sPost (AccountView.dataPtr poolA)).epoch = s.readU64 (ixS.ptr + 1) ∧
        (AboveStack (AccountView.keyPtr targetA) 32 →
          spansDisjoint (AccountView.dataPtr poolA) EpochPool.size (AccountView.keyPtr targetA) 32 →
          (EpochPool.read sPost (AccountView.dataPtr poolA)).target =
            readPubkey s (AccountView.keyPtr targetA)) ∧
        WritesOnly s sPost [(AccountView.dataPtr poolA, EpochPool.size)]) := by
  have hRun := hOk
  obtain ⟨n, cfgA, ixS, pidPtr, targetA, poolA, hp, hC1, hC2, hOpened⟩ :=
    incentives_initEpochPool_cap_within_schedule ACC_MEM_LO s sPost hLo hHi hRun
  unfold handleInitEpochPool GovernanceModule.checkRec GovernanceModule.checkSized
    GovernanceModule.checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  cases hparse.symm.trans hp
  cases hcursor.symm.trans hC1
  cases hcursor_1.symm.trans hC2
  refine ⟨n, cfgA, ixS, pidPtr, targetA, poolA, hparse, hcursor, hcursor_1, hreq.1, hreq.2,
    hreq_5, hreq_9, hreq_12, by simpa [u64_add_0] using hreq_14, hOpened.2.2.2.1, fun validPool => ?_⟩
  have hEp : (EpochPool.read sPost (AccountView.dataPtr poolA)).epoch = s.readU64 (ixS.ptr + 1) := by
    clear hreq hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11 hreq_12
      hreq_13 hreq_14 hreq_15 hreq_16 hreq_17 hreq_18 hparse hcursor hcursor_1 hderivePda
      hOpened hF₁ hRun
    svm_struct_update
  refine ⟨hEp, (hOpened.2.2.2.2 validPool).2.2.2, fun x high outside => ?_⟩
  refine hframe.mem x fun bad => ?_
  rcases bad with low | ((((((w | w) | w) | w) | w) | w) | w)
  · omega
  all_goals exact outside_field outside (.head _) validPool (by decide) w

theorem op1_initEpochPool_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hB : AgaveTxBounds c metas sg ix)
    (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleInitEpochPool ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    IncPoolLedgerInv cfg keys cs (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  have hLo : 161 ≤ s0.stackSp.toNat := show 161 ≤ STACK_MEM_HI.toNat by decide
  have hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨n, cfgA, ixS, pidPtr, targetA, poolA, hp, hC1, hC2, hnGe, hIxGe, hMk1, hMk2,
      hLen2, hMag0, hCan, hPost⟩ := initEpochPool_facts hLo hHi hOk
  obtain ⟨hn, ha0, hIxLen, hPidEq⟩ := parseIxOnly_slot0 hB hp
  have hLen3 : 3 ≤ metas.length := by
    have h3 := UInt64.le_iff_toNat_le.mp hnGe
    rw [hn, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hB.1 (by decide))] at h3
    exact h3
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hC1
  have ha1 : targetA = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hC1
  subst ha1
  have ha2 : poolA = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hC2
  subst ha2
  have hnd1 := nonDup_of_mem_marker hB h1lt hMk1
  have hnd2 := nonDup_of_mem_marker hB h2lt hMk2
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 104 := by
    have hN := congrArg UInt64.toNat (hInfo2.2.2.2.2.2.2.1.symm.trans hLen2)
    have hU : UInt64.size = 2 ^ 64 := rfl
    rw [UInt64.toNat_ofNat_of_lt' (by
      have := hInfo2.2.1
      omega)] at hN
    exact hN
  have hMag2Zero : byteArrayReadU32 (c.acctOrEmpty (metas[2]'h2lt).key).data 0 = 0 :=
    (readU32_slot_eq_magic (pid := cfg.incProg) hB h2lt hnd2 (by omega)).symm.trans hMag0
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat := hInfo2.1
  have hHi2 : (incSlotOf c metas sg 2).toNat + 88 +
      (c.acctOrEmpty (metas[2]'h2lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hPD2 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 2) (by omega)
  have hEpSz : EpochPool.size.toNat = 104 := rfl
  have hValidP : SpanValid (AccountView.dataPtr (incSlotOf c metas sg 2)) EpochPool.size :=
    ⟨by omega, by omega⟩
  obtain ⟨hEpEq, hTgtFn, hOnly⟩ := hPost hValidP
  have hMiss2 : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (incSlotOf c metas sg 2)) EpochPool.size x →
      sPost.mem x = s0.mem x := fun x hx hNot =>
    hOnly x (by omega) fun _ hMem => by
      cases hMem with
      | head => exact hNot
      | tail _ hNil => cases hNil
  have hOtherAcct : ∀ k, k ≠ (metas[2]'h2lt).key →
      ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    intro k hne2
    refine acct_same_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx => ?_
    have hjne2 : j ≠ 2 := fun h => hne2 (hkj.symm.trans (by
      subst h
      rfl))
    have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
      (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).1
    have hFullJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotFull inSpanNat
      rcases (hkj.symm ▸ hx) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals omega
    refine hMiss2 x (by
      rcases (hkj.symm ▸ hx) with ⟨h1, _⟩ | ⟨h1, _⟩
      all_goals omega) fun hIn =>
      inSlotFull_disjoint_of_ne c metas sg ix cfg.incProg hB h2lt hj (Ne.symm hjne2) hnd2 hndj hFullJ ?_
    unfold inSpan at hIn
    rw [hPD2, hEpSz] at hIn
    unfold incSlotOf at hIn
    exact ⟨by omega, by omega⟩
  have hCfgNe2 : cfg.cfgKey ≠ (metas[2]'h2lt).key := fun h =>
    absurd (hSz2.symm.trans (h ▸ inv.cfgLive.size)) (by decide)
  have hPoolNe2 : cfg.poolKey ≠ (metas[2]'h2lt).key := fun h => by
    have hMagP := inv.poolLive.magic
    unfold poolRecord at hMagP
    rw [h] at hMagP
    exact absurd (hMagP.symm.trans hMag2Zero) (by decide)
  have h2NotLive : ¬ isLivePoolFor cfg (commitTx c metas sg sPost) (metas[2]'h2lt).key ∧
      ¬ isLiveChkFor cfg (commitTx c metas sg sPost) (metas[2]'h2lt).key := by
    have h2Len : sPost.readU64 (incSlotOf c metas sg 2 + ABI.accDataLenOffset) = 104 := by
      have hL80 : (incSlotOf c metas sg 2 + ABI.accDataLenOffset).toNat = (incSlotOf c metas sg 2).toNat + 80 := by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (by omega), this]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hSame := readU64_eq_of_memEqRange (s1 := sPost) (s2 := s0)
        (a := incSlotOf c metas sg 2 + ABI.accDataLenOffset) (by omega) fun x ⟨hx1, hx2⟩ =>
        hMiss2 x (by omega) fun hIn => by
          unfold inSpan at hIn
          rw [hPD2, hEpSz] at hIn
          omega
      exact hSame.trans hLen2
    by_cases hW : metaIsWritable metas (metas[2]'h2lt).key = true
    · have hCommit := commitTx_writable_at_slot c metas sg sPost hW h2lt rfl hnd2
      let a' := readChainAcctFromSlot sPost (metas[2]'h2lt).key (incSlotOf c metas sg 2)
        (c.acctOrEmpty (metas[2]'h2lt).key).executable
      have hAc : (commitTx c metas sg sPost).accts (metas[2]'h2lt).key = some a' := hCommit
      have hSzA' : a'.data.size = 104 := by
        rw [readChainAcctFromSlot_size, h2Len]
        rfl
      constructor
      · intro hLiveP
        have hPRec : poolRecord (commitTx c metas sg sPost) (metas[2]'h2lt).key =
            EpochPool.read sPost (AccountView.dataPtr (incSlotOf c metas sg 2)) := by
          unfold poolRecord
          simp only [Chain.acctOrEmpty, hAc]
          let codec : TypedStructCodec EpochPool := svm_codec EpochPool
          exact codec.readBytes_eq hValidP fun idx hidx =>
            readChainAcctFromSlot_byte sPost _ _ _ idx (by
              rw [h2Len]
              exact hidx)
        have hLo1 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 1).toNat := hInfo1.1
        have hHi1 : (incSlotOf c metas sg 1).toNat + 88 +
            (c.acctOrEmpty (metas[1]'h1lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
        have hK1 : (AccountView.keyPtr (incSlotOf c metas sg 1)).toNat = (incSlotOf c metas sg 1).toNat + 8 := by
          have : ABI.accKeyOffset.toNat = 8 := rfl
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
        have hDisjP1 : spansDisjoint (AccountView.dataPtr (incSlotOf c metas sg 2)) EpochPool.size
            (AccountView.keyPtr (incSlotOf c metas sg 1)) 32 := by
          have hD : (incSlotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
              ABI.maxPermittedDataIncrease.toNat ≤ (incSlotOf c metas sg 2).toNat ∨
            (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
              ABI.maxPermittedDataIncrease.toNat ≤ (incSlotOf c metas sg 1).toNat :=
            serializeTx_nonDup_disj_slots c metas sg ix cfg.incProg hB h1lt h2lt (by decide) hnd1 hnd2
          have h32 : (32 : UInt64).toNat = 32 := rfl
          unfold spansDisjoint
          rw [hPD2, hK1, hEpSz, h32]
          rcases hD with h | h
          · right
            omega
          · left
            omega
        have hTgtCfg : (metas[1]'h1lt).key = cfg.targetKey :=
          ((hTgtFn ⟨by omega, by omega⟩ hDisjP1).trans hInfo1.2.2.2.1).symm.trans (hPRec ▸ hLiveP.2.2.1)
        have hEpCfg : s0.readU64 (ixS.ptr + 1) = cfg.epoch := hEpEq.symm.trans (hPRec ▸ hLiveP.2.2.2)
        have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
        have hU64 : UInt64.size = 2 ^ 64 := rfl
        have hIxLo : ACC_MEM_LO.toNat ≤ ixS.ptr.toNat ∧ ixS.ptr.toNat + ix.size + 32 < 2 ^ 64 ∧
            AboveStack pidPtr 32 := by
          have hV := hv.parseIxOnly_valid
          rw [hV] at hp
          cases hp
          have hNoW := hv.noWrap
          have hB22 := hB.2.2
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hIxSzLt : ix.size < 2 ^ 64 := by omega
          have hIxToNat : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' hIxSzLt
          have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg)).toNat =
              ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas sg) :=
            (hv.accPtr_toNat (Nat.le_refl _)).trans (by simp [totalAccsBytes])
          have hP1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8).toNat =
              ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas sg) + 8 := by
            rw [u64_add_toNat_noWrap (by omega), hAft, h8]
          have hP2 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size).toNat =
              ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas sg) + 8 + ix.size := by
            rw [u64_add_toNat_noWrap (by omega), hP1, hIxToNat]
          dsimp only
          exact ⟨by omega, by omega, ⟨by omega, by omega⟩⟩
        have h9 : 9 ≤ ix.size := by
          have hLe := UInt64.le_iff_toNat_le.mp hIxGe
          have h9u : (9 : UInt64).toNat = 9 := rfl
          rw [hIxLen, UInt64.toNat_ofNat_of_lt' (by omega), h9u] at hLe
          exact hLe
        have h1u : (1 : UInt64).toNat = 1 := rfl
        have h8u : (8 : UInt64).toNat = 8 := rfl
        have hIx1 : (ixS.ptr + 1).toNat = ixS.ptr.toNat + 1 := u64_add_toNat_noWrap (by omega)
        have hK2 : (AccountView.keyPtr (incSlotOf c metas sg 2)).toNat = (incSlotOf c metas sg 2).toNat + 8 := by
          have : ABI.accKeyOffset.toNat = 8 := rfl
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
        obtain ⟨bump2, hTry2⟩ := hCan ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hIxLo.2.2 ⟨by omega, by omega⟩
        obtain ⟨pbump, hPoolPda⟩ := hWf.poolPda
        rw [hInfo1.2.2.2.1, hTgtCfg, h8u,
          memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64, hEpCfg, hPidEq, hInfo2.2.2.2.1] at hTry2
        exact hPoolNe2 (pubkeyToBytes_injective
          (congrArg Prod.fst (Option.some.inj (hTry2.symm.trans hPoolPda)))).symm
      · intro ⟨a, ha, _, hSza, _, _, _, _⟩
        rw [Option.some.inj (ha.symm.trans hAc), hSzA'] at hSza
        exact absurd hSza (by decide)
    · have hEq := commitTx_not_writable_eq c metas sg sPost (k := (metas[2]'h2lt).key) (Bool.eq_false_iff.mpr hW)
      have hNoM : ∀ a, (commitTx c metas sg sPost).accts (metas[2]'h2lt).key = some a →
          a.data.size = 104 ∧ byteArrayReadU32 a.data 0 = 0 := fun a ha => by
        rw [hEq] at ha
        have hAEq : c.acctOrEmpty (metas[2]'h2lt).key = a := by simp [Chain.acctOrEmpty, ha]
        exact ⟨hAEq ▸ hSz2, hAEq ▸ hMag2Zero⟩
      exact ⟨fun ⟨⟨a, ha, _, _, hMa⟩, _, _, _⟩ => absurd (hMa.symm.trans (hNoM a ha).2) (by decide),
        fun ⟨a, ha, _, hSza, _, _, _, _⟩ => absurd ((hNoM a ha).1.symm.trans hSza) (by decide)⟩
  have hCfgSame := hOtherAcct cfg.cfgKey hCfgNe2
  have hPoolSame := hOtherAcct cfg.poolKey hPoolNe2
  have hCfgRec : cfgRecord (commitTx c metas sg sPost) cfg.cfgKey = cfgRecord c cfg.cfgKey := by
    unfold cfgRecord
    rw [hCfgSame.2.2]
  have hCO : cfgClaimOpenSlot cfg (commitTx c metas sg sPost) = cfgClaimOpenSlot cfg c := by
    unfold cfgClaimOpenSlot
    rw [hCfgRec]
  refine inv_of_unchanged_incProg inv (Nat.le_refl _)
    ⟨⟨hCfgSame.1 inv.cfgLive.exists_, hCfgSame.2.1.trans inv.cfgLive.ownerProg,
      (congrArg ByteArray.size hCfgSame.2.2).trans inv.cfgLive.size, hCfgRec ▸ inv.cfgLive.magic,
      hCfgRec ▸ inv.cfgLive.mint, hCfgRec ▸ inv.cfgLive.bump, hCfgRec ▸ inv.cfgLive.epochLenGe2,
      hCO ▸ inv.cfgLive.claimOpenFit⟩, hCO, by rw [hCfgRec]⟩
    ⟨hPoolSame.1 inv.poolLive.exists_, hPoolSame.2.1, hPoolSame.2.2⟩
    (fun k hk => by
      by_cases h2 : k = (metas[2]'h2lt).key
      · exact (h2NotLive.1 (h2 ▸ hk)).elim
      · have hS := hOtherAcct k h2
        exact (isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hk)
    (fun k => by
      by_cases h2 : k = (metas[2]'h2lt).key
      · subst h2
        refine ⟨fun h => (h2NotLive.2 h).elim, fun ⟨a, ha, _, hSza, _, _, _, _⟩ => ?_⟩
        have hAEq : c.acctOrEmpty (metas[2]'h2lt).key = a := by simp [Chain.acctOrEmpty, ha]
        exact absurd ((hAEq ▸ hSz2).symm.trans hSza) (by decide)
      · have hS := hOtherAcct k h2
        exact isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2)
    (fun k hk => by
      have hne : k ≠ (metas[2]'h2lt).key := fun h2 => by
        obtain ⟨a, ha, _, hSza, _, _, _, _⟩ := inv.chks.sound k hk
        have hAEq : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
        exact absurd ((hAEq ▸ h2 ▸ hSz2).symm.trans hSza) (by decide)
      exact (hOtherAcct k hne).2.2)

end Percolator.Verify.TypedIncClaimOp1Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp1Pres."
