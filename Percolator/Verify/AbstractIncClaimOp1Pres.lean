import Percolator.Verify.TypedIncentivesGenesisSpecs
import Percolator.Verify.AbstractIncClaimOp5Pres
import Percolator.Verify.AbstractIncStepOp1Frame

/-!
# Invariant Preservation for Op 1 (`InitEpochPool`)
-/
namespace Percolator.Verify.AbstractIncClaimOp1Pres
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractIncClaimOp5Pres

private theorem initEpochPool_facts {s sPost : SvmState}
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleInitEpochPool ACC_MEM_LO s = .ok () sPost) :
    ∃ n cfgA ixS pidPtr targetA poolA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok targetA s ∧
      AccountView.nextCursor targetA s = .ok poolA s ∧
      s.mem targetA = ABI.nonDupMarker ∧
      AtCanonicalPda s poolA pidPtr TAG_INC_POOL (AccountView.keyPtr targetA) (ixS.ptr + 1) 8 ∧
      (SpanValid (AccountView.dataPtr poolA) EpochPool.size →
        AboveStack (AccountView.keyPtr targetA) 32 →
        spansDisjoint (AccountView.dataPtr poolA) EpochPool.size (AccountView.keyPtr targetA) 32 →
        (EpochPool.read sPost (AccountView.dataPtr poolA)).target =
          readPubkey s (AccountView.keyPtr targetA)) := by
  obtain ⟨n, cfgA, ixS, pidPtr, targetA, poolA, hp, hC1, hC2, hOpened⟩ :=
    incentives_initEpochPool_cap_within_schedule ACC_MEM_LO s sPost hLo hHi hOk
  unfold handleInitEpochPool GovernanceModule.checkRec GovernanceModule.checkSized
    GovernanceModule.checkPdaKey AccountView.requireNonDup at hOk
  svm_symexec hOk
  cases hparse.symm.trans hp
  cases hcursor.symm.trans hC1
  exact ⟨n, cfgA, ixS, pidPtr, targetA, poolA, hparse, hcursor, hC2, hreq_5, hOpened.2.2.2.1,
    fun validPool => (hOpened.2.2.2.2 validPool).2.2.2⟩

theorem op1_initEpochPool_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hB : AgaveTxBounds c metas sg ix)
    (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleInitEpochPool ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    IncPoolLedgerInv cfg keys cs (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  obtain ⟨n, cfgA, ixS, pidPtr, targetA, poolA, hp, hC1, hC2, hMk1, hCan, hTgtFn⟩ :=
    initEpochPool_facts (show 161 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hOk
  obtain ⟨n', ix', pid', h0lt, h2lt, hp', -, hnd2, -, hSz2, hMag2Zero, h2Len, hValidP, -, hEpEq, hOther⟩ :=
    AbstractIncStepOp1Frame.op1_frame
      (cfg := ⟨cfg.incProg, cfg.cfgKey, cfg.cfgKey, cfg.cfgKey, cfg.cfgKey, cfg.cfgKey, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      hB hOk
  cases hp.symm.trans hp'
  obtain ⟨-, -, -, hPidEq⟩ := parseIxOnly_slot0 hB hp
  have h1lt : 1 < metas.length := by omega
  have ha1 : targetA = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hC1
  subst ha1
  have ha2 : poolA = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hC2
  subst ha2
  have hnd1 := nonDup_of_mem_marker hB h1lt hMk1
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat := hInfo2.1
  have hHi2 : (incSlotOf c metas sg 2).toNat + 88 +
      (c.acctOrEmpty (metas[2]'h2lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hPD2 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 2) (by omega)
  have hEpSz : EpochPool.size.toNat = 104 := rfl
  have hOtherAcct : ∀ k, k ≠ (metas[2]'h2lt).key →
      ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hne2 =>
    ⟨TypedGovSafetyDefs.commitTx_isSome_of_isSome c metas sg sPost k, hOther k (Ne.symm hne2)⟩
  have hCfgNe2 : cfg.cfgKey ≠ (metas[2]'h2lt).key := fun h =>
    absurd (hSz2.symm.trans (h ▸ inv.cfgLive.size)) (by decide)
  have hPoolNe2 : cfg.poolKey ≠ (metas[2]'h2lt).key := fun h => by
    have hMagP := inv.poolLive.magic
    rw [h] at hMagP
    exact absurd (hMagP.symm.trans hMag2Zero) (by decide)
  have h2NotLive : ¬ isLivePoolFor cfg (commitTx c metas sg sPost) (metas[2]'h2lt).key ∧
      ¬ isLiveChkFor cfg (commitTx c metas sg sPost) (metas[2]'h2lt).key := by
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
        have hK : ∀ a : Ptr, a.toNat + 88 < 2 ^ 64 → (AccountView.keyPtr a).toNat = a.toNat + 8 := fun a h => by
          have : ABI.accKeyOffset.toNat = 8 := rfl
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
        have hK1 := hK (incSlotOf c metas sg 1) (by omega)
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
          ((hTgtFn hValidP ⟨by omega, by omega⟩ hDisjP1).trans hInfo1.2.2.2.1).symm.trans (hPRec ▸ hLiveP.2.2.1)
        have hEpCfg : s0.readU64 (ixS.ptr + 1) = cfg.epoch := hEpEq.symm.trans (hPRec ▸ hLiveP.2.2.2)
        have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
        have hIxLo : ACC_MEM_LO.toNat ≤ ixS.ptr.toNat ∧ ixS.ptr.toNat + ix.size + 32 < 2 ^ 64 ∧
            AboveStack pidPtr 32 := by
          have hV := hv.parseIxOnly_valid
          rw [hV] at hp
          cases hp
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
        have h1u : (1 : UInt64).toNat = 1 := rfl
        have h8u : (8 : UInt64).toNat = 8 := rfl
        have hIx1 : (ixS.ptr + 1).toNat = ixS.ptr.toNat + 1 := u64_add_toNat_noWrap (by omega)
        have hK2 := hK (incSlotOf c metas sg 2) (by omega)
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
  have hNoChk2 : ¬ isLiveChkFor cfg c (metas[2]'h2lt).key := fun ⟨a, ha, _, hSza, _, _, _, _⟩ => by
    have hAEq : c.acctOrEmpty (metas[2]'h2lt).key = a := by simp [Chain.acctOrEmpty, ha]
    exact absurd ((hAEq ▸ hSz2).symm.trans hSza) (by decide)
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
        exact ⟨fun h => (h2NotLive.2 h).elim, fun h => (hNoChk2 h).elim⟩
      · have hS := hOtherAcct k h2
        exact isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2)
    (fun k hk => (hOtherAcct k fun h2 => hNoChk2 (h2 ▸ inv.chks.sound k hk)).2.2)

end Percolator.Verify.AbstractIncClaimOp1Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp1Pres."
