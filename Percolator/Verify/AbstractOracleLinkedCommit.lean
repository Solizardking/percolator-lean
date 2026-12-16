import Percolator.Verify.AbstractOracleLinkedWriteback
import Percolator.Verify.AbstractAuthenticLinkedCommitOther
import Percolator.Verify.AbstractOracleLinkedSlots
import Percolator.Verify.AbstractAuthenticLinkedCpiSpecs
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.Hygiene

/-!
Commit of the 2-account Core `UpdateOracle` CPI of `OracleAdapter` Op 1 (Issue #176).

`slots_apart` is the disjointness of two non-duplicate serialized slots. `orc_commit` compares the commit of
the caller's final state `post` on the outer transaction with the commit of the replayed top-level Core
post-state `t2` on the 2-account transaction over the same pre-state chain `c`: the market account (outer
slot 1) is the same account in both, and every key other than the adapter (slot 0) and the market keeps its
owner, data and executable flag from `c` (`AgaveAuto.AccountFrame`). `post` may differ from the CPI result
`vEnd` inside the adapter data and its realloc padding, which covers the publication commit after the CPI.
-/
namespace Percolator.Verify.AbstractOracleLinkedCommit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedMemEq Percolator.Verify.AbstractAuthenticLinkedCommitPrims
open Percolator.Verify.AbstractAuthenticLinkedCommitSlot Percolator.Verify.AbstractAuthenticLinkedCommitOther
open Percolator.Verify.AbstractAuthenticLinkedCommitWriteback Percolator.Verify.AbstractOracleLinkedWriteback
open Percolator.Verify.AbstractOracleLinkedSlots

/-- Two distinct non-duplicate slots occupy disjoint `[ptr, ptr + 88 + dataLen + 10240)` ranges above the
    stack. -/
theorem slots_apart {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {i j : Nat} (hi : i < specs.length)
    (hj : j < specs.length) (hne : i ≠ j) (hNi : (specs[i]'hi).isDup = false)
    (hNj : (specs[j]'hj).isDup = false) :
    (STACK_MEM_HI.toNat < (accPtr ACC_MEM_LO specs i).toNat ∧
      (accPtr ACC_MEM_LO specs i).toNat + 88 + (specs[i]'hi).dataLen.toNat < 2 ^ 64) ∧
    ((accPtr ACC_MEM_LO specs i).toNat + 88 + (specs[i]'hi).dataLen.toNat + 10240 ≤
        (accPtr ACC_MEM_LO specs j).toNat ∨
      (accPtr ACC_MEM_LO specs j).toNat + 88 + (specs[j]'hj).dataLen.toNat + 10240 ≤
        (accPtr ACC_MEM_LO specs i).toNat) := by
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hD := slot_disj_other hv hi hj hne
  obtain ⟨h1a, h2a, h3a, _, h5a, h6a⟩ := nonDup_slot_bounds hv hi hNi
  obtain ⟨_, _, h3b, _, h5b, _⟩ := nonDup_slot_bounds hv hj hNj
  rw [h3a] at h5a
  rw [h3b] at h5b
  exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem orc_commit {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix cpiIx : ByteArray}
    {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {sP v vEnd post cs' t2 : SvmState} {call : CpiCallArgs}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 5 ≤ metas.length)
    (hNd : ∀ k : Fin 5, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hClean : CleanAbove c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) sP)
    (hHi : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbove : ∀ p : Ptr, sP.stackSp.toNat ≤ p.toNat → v.mem p = sP.mem p)
    (hInfosEnd : call.infosPtr.toNat + 56 * 2 ≤ STACK_MEM_HI.toNat)
    (hPrivV : (call.inv v).callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).callerSlotPrivileges)
    (hNe13 : (metas[1]'(by omega)).key ≠ (metas[3]'(by omega)).key)
    (hRes : resolveCpiInfos v.mem (call.inv v) = some (call.inv v).infos)
    (hInfosEq : (call.inv v).infos = expectedCpiInfosList sP call.infosPtr
      [accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1, accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3])
    (hWr0 : cpiMetaAllowsWrite v.mem (call.inv v)
      (expectedCpiInfo sP call.infosPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)) = true)
    (hWr1 : cpiMetaAllowsWrite v.mem (call.inv v)
      (expectedCpiInfo sP (call.infosPtr + 56) (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3)) = false)
    (hSpecsEq : cpiCalleeAccSpecs v.mem (call.inv v) = txAccSpecs c
      [⟨(metas[1]'(by omega)).key, true⟩, ⟨(metas[3]'(by omega)).key, false⟩] [(metas[3]'(by omega)).key])
    (hAgB : AgaveTxBounds c [⟨(metas[1]'(by omega)).key, true⟩, ⟨(metas[3]'(by omega)).key, false⟩]
      [(metas[3]'(by omega)).key] cpiIx)
    (hMem2 : t2.mem = cs'.mem)
    (hEndMem : ∀ a : UInt64, vEnd.mem a =
      if cpiAddrWritable v.mem (commitCpiCalleeWritable v.mem (call.inv v) cs') (call.inv v) a .committed then
        commitCpiCalleeWritable v.mem (call.inv v) cs' a
      else v.mem a)
    (hLens : t2.readU64 (accPtr ACC_MEM_LO (txAccSpecs c
        [⟨(metas[1]'(by omega)).key, true⟩, ⟨(metas[3]'(by omega)).key, false⟩] [(metas[3]'(by omega)).key]) 0 +
        ABI.accDataLenOffset) = ((txAccSpecs c metas sg)[1]'(by
          rw [txAccSpecs_length]
          omega)).dataLen ∧
      ((txAccSpecs c metas sg)[1]'(by
        rw [txAccSpecs_length]
        omega)).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hPost : CleanAbove c metas sg vEnd post) :
    let k1 := (metas[1]'(by omega)).key
    let k3 := (metas[3]'(by omega)).key
    (commitTx c metas sg post).accts k1 = (commitTx c [⟨k1, true⟩, ⟨k3, false⟩] [k3] t2).accts k1 ∧
    AccountFrame c (commitTx c metas sg post) (fun key => key = (metas[0]'(by omega)).key ∨ key = k1) ∧
    (∀ a, (commitTx c metas sg post).accts (metas[0]'(by omega)).key = some a →
      a.owner = (c.acctOrEmpty (metas[0]'(by omega)).key).owner) := by
  intro k1 k3
  let s0 := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
  let oSpecs := txAccSpecs c metas sg
  let cpiMetas : List TxAccMeta := [⟨k1, true⟩, ⟨k3, false⟩]
  let cSpecs := txAccSpecs c cpiMetas [k3]
  have hOL : oSpecs.length = metas.length := txAccSpecs_length c metas sg
  have hCL : cSpecs.length = 2 := txAccSpecs_length c cpiMetas [k3]
  have hvO : ValidSerializedInput s0 ACC_MEM_LO oSpecs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hvC : ValidSerializedInput (serializeTx c cpiMetas [k3] cpiIx coreId) ACC_MEM_LO cSpecs
      (UInt64.ofNat cpiIx.size) := serializeTx_valid_input_of_bounds c cpiMetas [k3] cpiIx coreId hAgB
  have hAg1 := clean_slot bounds hClean (j := 1) (by omega) (by decide) (hNd 1) (hNd 0)
  have hAg3 := clean_slot bounds hClean (j := 3) (by omega) (by decide) (hNd 3) (hNd 0)
  let a1 := accPtr ACC_MEM_LO oSpecs 1
  let l1 := (oSpecs[1]'(by omega)).dataLen
  have hOB1 : STACK_MEM_HI.toNat < a1.toNat ∧ a1.toNat + 88 + l1.toNat < 2 ^ 64 := hAg1.2.2.2.2.2.2.2.2.2.1
  have hDl1 : sP.readU64 (a1 + ABI.accDataLenOffset) = l1 := hAg1.2.2.2.2.1
  have hNodupK : ([k1, k3]).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hNe13 (List.mem_singleton.mp h), by simp⟩
  have hCNd (i : Fin 2) : (cSpecs[i.val]'(by omega)).isDup = false := by
    dsimp only [cSpecs]
    unfold txAccSpecs
    simp only [txAccSpecs_of_nodup c cpiMetas [k3] [] cpiMetas hNodupK, List.getElem_map]
  have hCB : (accPtr ACC_MEM_LO cSpecs 0).toNat + 88 + l1.toNat < 2 ^ 64 := by
    obtain ⟨_, _, h3, _, h5, h6⟩ := nonDup_slot_bounds hvC (k := 0) (by omega) (hCNd 0)
    have hF : (cSpecs[0]'(by omega)).dataLen = l1 := by
      have h0 := (txAccSpecs_nonDup_fields c cpiMetas [k3] (j := 0) (show 0 < 2 by decide) (hCNd 0)).2.2.2.2.2.2
      have hSz : (c.acctOrEmpty k1).data.size = l1.toNat := hAg1.2.2.2.1
      change (cSpecs[0]'(by omega)).dataLen = UInt64.ofNat (c.acctOrEmpty k1).data.size at h0
      rw [hSz, UInt64.ofNat_toNat] at h0
      exact h0
    rw [h3, hF] at h5
    omega
  have hInfosMk : (call.inv v).infos =
      [mkInfo call.infosPtr a1 l1 (sP.mem (a1 + ABI.accIsSignerOffset) != 0)
        (sP.mem (a1 + ABI.accIsWritableOffset) != 0),
       mkInfo (call.infosPtr + 56) (accPtr ACC_MEM_LO oSpecs 3) (oSpecs[3]'(by omega)).dataLen
        (sP.mem (accPtr ACC_MEM_LO oSpecs 3 + ABI.accIsSignerOffset) != 0)
        (sP.mem (accPtr ACC_MEM_LO oSpecs 3 + ABI.accIsWritableOffset) != 0)] := by
    rw [hInfosEq]
    dsimp only [expectedCpiInfosList]
    simp only [List.cons.injEq, and_true]
    exact ⟨expectedInfo_eq_mkInfo hDl1, expectedInfo_eq_mkInfo hAg3.2.2.2.2.1⟩
  have hW0 : cpiMetaAllowsWrite v.mem (call.inv v) (mkInfo call.infosPtr a1 l1
      (sP.mem (a1 + ABI.accIsSignerOffset) != 0) (sP.mem (a1 + ABI.accIsWritableOffset) != 0)) = true :=
    (expectedInfo_eq_mkInfo hDl1) ▸ hWr0
  have hW1 := (expectedInfo_eq_mkInfo hAg3.2.2.2.2.1) ▸ hWr1
  obtain ⟨hProp, hOut⟩ := orc_writeback hMem2 hRes hInfosMk hSpecsEq hCL hCNd ⟨hW0, hW1⟩ hInfosEnd hOB1 hCB hLens
  have hSA (j : Nat) (hj : j < oSpecs.length) (hne : j ≠ 1) (hNj : (oSpecs[j]'hj).isDup = false) :=
    slots_apart hvO hj (j := 1) (by omega) hne hNj (hNd 1)
  have hD0 := (hSA 0 (by omega) (by decide) (hNd 0)).2
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hData0 : (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat = (accPtr ACC_MEM_LO oSpecs 0).toNat + 88 := by
    have hb := (hSA 0 (by omega) (by decide) (hNd 0)).1
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega)]
    rfl
  have hNot0 (x : Ptr) (hlo : a1.toNat ≤ x.toNat) (hhi : x.toNat < a1.toNat + 88 + l1.toNat) :
      ¬ (∃ h0 : 0 < oSpecs.length, (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat + (oSpecs[0]'h0).dataLen.toNat +
          10240) := by
    rintro ⟨h0, hIn⟩
    have hIn' : (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat + (oSpecs[0]'h0).dataLen.toNat +
          10240 := hIn
    rw [hData0] at hIn'
    have hlo' : (accPtr ACC_MEM_LO oSpecs 1).toNat ≤ x.toNat := hlo
    have hhi' : x.toNat < (accPtr ACC_MEM_LO oSpecs 1).toNat + 88 + (oSpecs[1]'(by omega)).dataLen.toNat := hhi
    omega
  have hKM : (commitTx c metas sg post).accts k1 = (commitTx c cpiMetas [k3] t2).accts k1 := by
    have hEq1 : readChainAcctFromSlot vEnd k1 a1 (c.acctOrEmpty k1).executable =
        readChainAcctFromSlot t2 k1 (accPtr ACC_MEM_LO cSpecs 0) (c.acctOrEmpty k1).executable :=
      readChainAcct_committed_slot hMem2 hLens.1 hLens.2 (by
        rw [hInfosMk]
        exact List.mem_cons_self) hW0 hEndMem hProp
        (by omega) hOB1.2 hCB
    have hDlEnd : (vEnd.readU64 (a1 + ABI.accDataLenOffset)).toNat = l1.toNat := by
      have h := congrArg (fun a => a.data.size) hEq1
      simp only [readChainAcctFromSlot_size] at h
      exact h.trans (congrArg UInt64.toNat hLens.1)
    have hEq2 : readChainAcctFromSlot post k1 a1 (c.acctOrEmpty k1).executable =
        readChainAcctFromSlot vEnd k1 a1 (c.acctOrEmpty k1).executable :=
      readChainAcct_eq_of_mem_slot (by
        rw [hDlEnd]
        exact hOB1.2) fun x hlo hhi => by
        rw [hDlEnd] at hhi
        exact hPost x (by omega) (hNot0 x (by omega) hhi)
    have hWO : metaIsWritable metas k1 = true :=
      metaIsWritable_of_cpiMetaAllowsWrite bounds (j := 1) (by omega) (hNd 1) hPrivV hWr0
    have hWC : metaIsWritable cpiMetas k1 = true := by simp [cpiMetas, metaIsWritable]
    rw [commitTx_writable_at_slot c metas sg post hWO (j := 1) (by omega) rfl (hNd 1),
      commitTx_writable_at_slot c cpiMetas [k3] t2 hWC (j := 0) (show 0 < 2 by decide) rfl (hCNd 0)]
    exact congrArg some (hEq2.trans hEq1)
  let W : Ptr → Prop := fun x =>
    (∃ h0 : 0 < oSpecs.length, (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat ≤ x.toNat ∧
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat + (oSpecs[0]'h0).dataLen.toNat + 10240) ∨
    (a1.toNat ≤ x.toNat ∧ x.toNat < a1.toNat + 88 + l1.toNat)
  have hFrame : MemStackOr s0 post W := fun x hx => by
    have hHiX : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
    have hN0 : ¬ (∃ h0 : 0 < oSpecs.length, (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat + (oSpecs[0]'h0).dataLen.toNat +
          10240) := fun h => hx (Or.inr (Or.inl h))
    have hN1 : ¬ (a1.toNat ≤ x.toNat ∧ x.toNat < a1.toNat + 88 + l1.toNat) := fun h => hx (Or.inr (Or.inr h))
    rw [hPost x hHiX hN0, hEndMem x, hOut x hHiX (by omega), hAbove x (Nat.le_trans hHi hHiX)]
    exact hClean x hHiX hN0
  have avoid : SlotsAvoid c metas sg (fun key => key = (metas[0]'(by omega)).key ∨ key = k1) W := by
    intro j hj nd clean x hx hw
    have hjS : j < oSpecs.length := by omega
    have hj0 : j ≠ 0 := fun h => clean (Or.inl (by simp [h]))
    have hj1 : j ≠ 1 := fun h => clean (Or.inr (by simp [h, k1]))
    have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = (oSpecs[j]'hjS).dataLen.toNat := by
      have hF := (txAccSpecs_nonDup_fields c metas sg hj nd).2.2.2.2.2.2
      have hBnd : (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
        bounds.2.1 (metas[j]'hj) (List.getElem_mem _)
      change (oSpecs[j]'hjS).dataLen = _ at hF
      rw [hF, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    obtain ⟨⟨hb1, hb2⟩, hA1⟩ := hSA j hjS hj1 nd
    obtain ⟨_, hA0⟩ := slots_apart hvO hjS (j := 0) (by omega) hj0 nd (hNd 0)
    have n40 : (40 : UInt64).toNat = 40 := rfl
    have n80 : (80 : UInt64).toNat = 80 := rfl
    have e40 : (accPtr ACC_MEM_LO oSpecs j + 40).toNat = (accPtr ACC_MEM_LO oSpecs j).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have e80 : (accPtr ACC_MEM_LO oSpecs j + 80).toNat = (accPtr ACC_MEM_LO oSpecs j).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have e88 : (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs j)).toNat = (accPtr ACC_MEM_LO oSpecs j).toNat + 88 := by
      rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega)]
      rfl
    have hIn : (accPtr ACC_MEM_LO oSpecs j).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO oSpecs j).toNat + 88 + (oSpecs[j]'hjS).dataLen.toNat := by
      rw [hSz] at hx
      unfold inSlotHeaderOrData inSpanNat at hx
      rw [e40, e80, e88] at hx
      omega
    rcases hw with ⟨h0, hIn0⟩ | hIn1
    · have hIn' : (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat ≤ x.toNat ∧
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat + (oSpecs[0]'h0).dataLen.toNat +
            10240 := hIn0
      rw [hData0] at hIn'
      omega
    · have hlo' : (accPtr ACC_MEM_LO oSpecs 1).toNat ≤ x.toNat := hIn1.1
      have hhi' : x.toNat < (accPtr ACC_MEM_LO oSpecs 1).toNat + 88 + (oSpecs[1]'(by omega)).dataLen.toNat := hIn1.2
      omega
  refine ⟨hKM, accountFrame_of_avoid (pid := modId) bounds rfl hFrame avoid, fun a ha => ?_⟩
  by_cases hw : metaIsWritable metas (metas[0]'(by omega)).key = true
  · rw [commitTx_writable_at_slot c metas sg post hw (j := 0) (by omega) rfl (hNd 0)] at ha
    cases ha
    have hb := (hSA 0 (by omega) (by decide) (hNd 0)).1
    have n40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have eO : (AccountView.ownerPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat = (accPtr ACC_MEM_LO oSpecs 0).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have hRd : readPubkey post (AccountView.ownerPtr (accPtr ACC_MEM_LO oSpecs 0)) =
        readPubkey s0 (AccountView.ownerPtr (accPtr ACC_MEM_LO oSpecs 0)) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => hFrame x (by
        unfold inSpan at hx
        have n32 : (32 : UInt64).toNat = 32 := rfl
        rintro (hlt | ⟨_, hIn⟩ | hIn)
        · omega
        · rw [hData0] at hIn
          omega
        · have hlo' : (accPtr ACC_MEM_LO oSpecs 1).toNat ≤ x.toNat := hIn.1
          have hhi' : x.toNat < (accPtr ACC_MEM_LO oSpecs 1).toNat + 88 +
              (oSpecs[1]'(by omega)).dataLen.toNat := hIn.2
          omega)
    have hSlot0 := hvO.slotsValid 0 (by omega)
    simp only [ValidAccSlot, show (oSpecs[0]'(by omega)).isDup = false from hNd 0, Bool.false_eq_true,
      ↓reduceIte] at hSlot0
    exact hRd.trans (hSlot0.2.2.2.2.2.1.trans (txAccSpecs_nonDup_fields c metas sg (j := 0) (by omega) (hNd 0)).2.1)
  · rw [commitTx_readOnly_eq c metas sg post (Bool.eq_false_iff.mpr hw)] at ha
    exact (acctOrEmpty_eq_of_lookup ha).symm ▸ rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedCommit."
end Percolator.Verify.AbstractOracleLinkedCommit
