import Percolator.Verify.AbstractLinkedCpi7Other
import Percolator.Verify.AbstractAuthenticLinkedCommit

/-!
Slot-generic 7-account linked Core CPI: commit equality (Issue #176).

`gen7_commit_eq` is `AbstractAuthenticLinkedCommit.committed_cpi7_commit_eq` for seven pairwise distinct outer
slots: for every key, committing the caller's post-CPI state on the outer transaction equals committing the
replayed top-level Core post-state `cs2'` on the pre-CPI commit `cMid` with the seven CPI metas.
-/
namespace Percolator.Verify.AbstractLinkedCpi7Commit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedMarshal Percolator.Verify.AbstractAuthenticLinkedMemEq
open Percolator.Verify.AbstractAuthenticLinkedCommitPrims Percolator.Verify.AbstractAuthenticLinkedCommit7
open Percolator.Verify.AbstractAuthenticLinkedCommitSlot Percolator.Verify.AbstractAuthenticLinkedCommitWriteback
open Percolator.Verify.AbstractAuthenticLinkedCommitOther Percolator.Verify.AbstractLinkedCpi7Bridge
open Percolator.Verify.AbstractLinkedCpi7Other

theorem gen7_commit_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler}
    {cpiStart u cpiEnd cs' cs2' : SvmState} {call : CpiCallArgs} {dp : Ptr} {j0 j1 j2 j3 j4 j5 j6 : Fin 10}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hD : Distinct7 j0 j1 j2 j3 j4 j5 j6)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (specs[0]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (specs[1]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x))
    (hHi : cpiStart.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWire : let specs := txAccSpecs c metas sg
      CpiInvokeSpec cpiStart u call (accPtr ACC_MEM_LO specs 9) ⟨dp, 9⟩
        [(accPtr ACC_MEM_LO specs j0.val, 1, 0), (accPtr ACC_MEM_LO specs j1.val, 1, 0),
         (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs j3.val, 1, 0),
         (accPtr ACC_MEM_LO specs j4.val, 0, 0), (accPtr ACC_MEM_LO specs j5.val, 1, 0),
         (accPtr ACC_MEM_LO specs j6.val, 0, 0)]
        [accPtr ACC_MEM_LO specs j0.val, accPtr ACC_MEM_LO specs j1.val, accPtr ACC_MEM_LO specs j2.val,
         accPtr ACC_MEM_LO specs j3.val, accPtr ACC_MEM_LO specs j4.val, accPtr ACC_MEM_LO specs j5.val,
         accPtr ACC_MEM_LO specs j6.val])
    (hPrivStart : cpiStart.callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).callerSlotPrivileges)
    (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
    (hLenI : (call.inv u).infos.length = 7)
    (hInfosEq : (call.inv u).infos = expectedCpiInfosList cpiStart call.infosPtr
      [accPtr ACC_MEM_LO (txAccSpecs c metas sg) j0.val, accPtr ACC_MEM_LO (txAccSpecs c metas sg) j1.val,
       accPtr ACC_MEM_LO (txAccSpecs c metas sg) j2.val, accPtr ACC_MEM_LO (txAccSpecs c metas sg) j3.val,
       accPtr ACC_MEM_LO (txAccSpecs c metas sg) j4.val, accPtr ACC_MEM_LO (txAccSpecs c metas sg) j5.val,
       accPtr ACC_MEM_LO (txAccSpecs c metas sg) j6.val])
    (hWrIdx : ∀ (idx : Fin 7) (hIdx : idx.val < (call.inv u).infos.length),
      cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[idx.val]'hIdx) =
        (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5))
    (hSpecsEq : let cMid := commitTx c metas sg cpiStart
      let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
      let cpiMetas : List TxAccMeta :=
        [⟨k j0, true⟩, ⟨k j1, true⟩, ⟨k j2, false⟩, ⟨k j3, true⟩, ⟨k j4, false⟩, ⟨k j5, true⟩, ⟨k j6, false⟩]
      cpiCalleeAccSpecs u.mem (call.inv u) = txAccSpecs cMid cpiMetas [k j2])
    (hAgB : let cMid := commitTx c metas sg cpiStart
      let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
      let cpiMetas : List TxAccMeta :=
        [⟨k j0, true⟩, ⟨k j1, true⟩, ⟨k j2, false⟩, ⟨k j3, true⟩, ⟨k j4, false⟩, ⟨k j5, true⟩, ⟨k j6, false⟩]
      AgaveTxBounds cMid cpiMetas [k j2] ByteArray.empty)
    (hMem2 : cs2'.mem = cs'.mem)
    (hEndMem : ∀ a : UInt64, cpiEnd.mem a =
      if cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem (call.inv u) cs') (call.inv u) a .committed then
        commitCpiCalleeWritable u.mem (call.inv u) cs' a
      else u.mem a)
    (hLens : Gen7Lens c metas sg hLen j0 j1 j2 j3 j4 j5 j6 cpiStart cs2') (key : Pubkey) :
    let cMid := commitTx c metas sg cpiStart
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k j0, true⟩, ⟨k j1, true⟩, ⟨k j2, false⟩, ⟨k j3, true⟩, ⟨k j4, false⟩, ⟨k j5, true⟩, ⟨k j6, false⟩]
    (commitTx c metas sg cpiEnd).accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key := by
  intro cMid k cpiMetas
  obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩,
    ⟨h45, h46⟩, h56⟩ := hD.ne
  let oSpecs := txAccSpecs c metas sg
  let cSpecs := txAccSpecs cMid cpiMetas [k j2]
  have hOL : 10 ≤ oSpecs.length := by
    rw [txAccSpecs_length]
    exact hLen
  have hCL : cSpecs.length = 7 := txAccSpecs_length cMid cpiMetas [k j2]
  have hCM : cpiMetas.length = 7 := rfl
  have hvO : ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      ACC_MEM_LO oSpecs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hvC : ValidSerializedInput (serializeTx cMid cpiMetas [k j2] ByteArray.empty coreId)
      ACC_MEM_LO cSpecs 0 :=
    serializeTx_valid_input_of_bounds cMid cpiMetas [k j2] ByteArray.empty coreId hAgB
  have hAgree (j : Fin 10) := cMid_slot_agree bounds hLen hNd hW0 hW1 hFr j
  have hNe (a b : Fin 10) (h : a.val ≠ b.val) : k a ≠ k b :=
    txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) h (hNd a) (hNd b)
  have hNodupK : ([k j0, k j1, k j2, k j3, k j4, k j5, k j6]).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨hNe j0 j1 h01, hNe j0 j2 h02, hNe j0 j3 h03, hNe j0 j4 h04,
        hNe j0 j5 h05, hNe j0 j6 h06⟩,
      ⟨hNe j1 j2 h12, hNe j1 j3 h13, hNe j1 j4 h14, hNe j1 j5 h15, hNe j1 j6 h16⟩,
      ⟨hNe j2 j3 h23, hNe j2 j4 h24, hNe j2 j5 h25, hNe j2 j6 h26⟩,
      ⟨hNe j3 j4 h34, hNe j3 j5 h35, hNe j3 j6 h36⟩,
      ⟨hNe j4 j5 h45, hNe j4 j6 h46⟩, hNe j5 j6 h56⟩
  have hCNd (i : Fin 7) : (cSpecs[i.val]'(by omega)).isDup = false := by
    dsimp only [cSpecs]
    unfold txAccSpecs
    simp only [txAccSpecs_of_nodup cMid cpiMetas [k j2] [] cpiMetas hNodupK, List.getElem_map]
  have hOB (j : Fin 10) : STACK_MEM_HI.toNat < (accPtr ACC_MEM_LO oSpecs j.val).toNat ∧
      (accPtr ACC_MEM_LO oSpecs j.val).toNat + 88 + (oSpecs[j.val]'(by omega)).dataLen.toNat < 2 ^ 64 ∧
      cpiStart.readU64 (accPtr ACC_MEM_LO oSpecs j.val + ABI.accDataLenOffset) =
        (oSpecs[j.val]'(by omega)).dataLen := by
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hvO (Nat.lt_of_lt_of_le j.isLt hOL) (hNd j)
    rw [h3] at h5
    exact ⟨by omega, by omega, (hAgree j).2.2.2.2.1⟩
  have hODisj (a b : Fin 10) (h : a.val ≠ b.val) :
      (accPtr ACC_MEM_LO oSpecs a.val).toNat + 88 + (oSpecs[a.val]'(by omega)).dataLen.toNat ≤
        (accPtr ACC_MEM_LO oSpecs b.val).toNat ∨
      (accPtr ACC_MEM_LO oSpecs b.val).toNat + 88 + (oSpecs[b.val]'(by omega)).dataLen.toNat ≤
        (accPtr ACC_MEM_LO oSpecs a.val).toNat := by
    have hD := slot_disj_other hvO (Nat.lt_of_lt_of_le a.isLt hOL) (Nat.lt_of_lt_of_le b.isLt hOL) h
    obtain ⟨_, _, h3a, _, h5a, _⟩ := nonDup_slot_bounds hvO (Nat.lt_of_lt_of_le a.isLt hOL) (hNd a)
    obtain ⟨_, _, h3b, _, h5b, _⟩ := nonDup_slot_bounds hvO (Nat.lt_of_lt_of_le b.isLt hOL) (hNd b)
    rw [h3a] at h5a
    rw [h3b] at h5b
    omega
  have hCB (i : Fin 7) (j : Fin 10) (hKm : (cpiMetas[i.val]'(by omega)).key = k j) :
      (accPtr ACC_MEM_LO cSpecs i.val).toNat + 88 + (oSpecs[j.val]'(by omega)).dataLen.toNat < 2 ^ 64 := by
    obtain ⟨_, _, h3, _, h5, h6⟩ := nonDup_slot_bounds hvC (by omega) (hCNd i)
    have hF : (cSpecs[i.val]'(by omega)).dataLen = (oSpecs[j.val]'(by omega)).dataLen := by
      have h0 := (txAccSpecs_nonDup_fields cMid cpiMetas [k j2] (by omega) (hCNd i)).2.2.2.2.2.2
      rw [hKm, (hAgree j).2.2.2.1, UInt64.ofNat_toNat] at h0
      exact h0
    rw [h3, hF] at h5
    omega
  let mk (p : Ptr) (j : Fin 10) := mkInfo p (accPtr ACC_MEM_LO oSpecs j.val) (oSpecs[j.val]'(by omega)).dataLen
    (cpiStart.mem (accPtr ACC_MEM_LO oSpecs j.val + ABI.accIsSignerOffset) != 0)
    (cpiStart.mem (accPtr ACC_MEM_LO oSpecs j.val + ABI.accIsWritableOffset) != 0)
  have hInfosMk : (call.inv u).infos =
      [mk call.infosPtr j0, mk (call.infosPtr + 56) j1, mk (call.infosPtr + 56 + 56) j2,
       mk (call.infosPtr + 56 + 56 + 56) j3, mk (call.infosPtr + 56 + 56 + 56 + 56) j4,
       mk (call.infosPtr + 56 + 56 + 56 + 56 + 56) j5, mk (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) j6] := by
    change (call.inv u).infos = _
    rw [hInfosEq]
    dsimp only [expectedCpiInfosList]
    simp only [List.cons.injEq, and_true]
    exact ⟨expectedInfo_eq_mkInfo (hOB j0).2.2, expectedInfo_eq_mkInfo (hOB j1).2.2,
      expectedInfo_eq_mkInfo (hOB j2).2.2, expectedInfo_eq_mkInfo (hOB j3).2.2,
      expectedInfo_eq_mkInfo (hOB j4).2.2, expectedInfo_eq_mkInfo (hOB j5).2.2,
      expectedInfo_eq_mkInfo (hOB j6).2.2⟩
  have hWrM (idx : Fin 7) (b : Bool) (hB : (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5) = b) :
      cpiMetaAllowsWrite u.mem (call.inv u) ([mk call.infosPtr j0, mk (call.infosPtr + 56) j1,
        mk (call.infosPtr + 56 + 56) j2, mk (call.infosPtr + 56 + 56 + 56) j3,
        mk (call.infosPtr + 56 + 56 + 56 + 56) j4, mk (call.infosPtr + 56 + 56 + 56 + 56 + 56) j5,
        mk (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) j6][idx.val]'idx.isLt) = b := by
    have h := hWrIdx idx (by omega)
    simp only [hInfosMk] at h
    exact h.trans hB
  have hSum := cpi7_writeback_summary hMem2 hRes hInfosMk hSpecsEq hCL hCNd
    ⟨hWrM 0 true rfl, hWrM 1 true rfl, hWrM 2 false rfl, hWrM 3 true rfl,
     hWrM 4 false rfl, hWrM 5 true rfl, hWrM 6 false rfl⟩ hWire.infosEnd
    ⟨⟨(hOB j0).1, (hOB j0).2.1⟩, ⟨(hOB j1).1, (hOB j1).2.1⟩, ⟨(hOB j3).1, (hOB j3).2.1⟩, ⟨(hOB j5).1, (hOB j5).2.1⟩⟩
    ⟨hCB 0 j0 rfl, hCB 1 j1 rfl, hCB 3 j3 rfl, hCB 5 j5 rfl⟩
    ⟨hODisj j0 j1 h01, hODisj j0 j3 h03, hODisj j0 j5 h05,
     hODisj j1 j3 h13, hODisj j1 j5 h15, hODisj j3 j5 h35⟩ hLens
  have hPrivInv : (call.inv u).callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).callerSlotPrivileges :=
    hWire.privileges.trans hPrivStart
  have hExEq (j : Fin 10) : (cMid.acctOrEmpty (k j)).executable = (c.acctOrEmpty (k j)).executable := by
    have hE1 := (hAgree j).2.2.2.2.2.1
    have hE2 := (txAccSpecs_nonDup_fields c metas sg (by omega) (hNd j)).2.2.2.2.2.1
    rw [hE1, hE2]
    cases (c.acctOrEmpty (k j)).executable
    all_goals rfl
  have hStackEnd : call.infosPtr.toNat + 56 * 7 ≤ STACK_MEM_HI.toNat := hWire.infosEnd
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hStep (p : Ptr) (hp : p.toNat + 56 ≤ STACK_MEM_HI.toNat) : (p + 56).toNat = p.toNat + 56 :=
    u64_add_toNat_noWrap (by omega)
  have hp1 := hStep call.infosPtr (by omega)
  have hp2 := hStep (call.infosPtr + 56) (by omega)
  have hp3 := hStep (call.infosPtr + 56 + 56) (by omega)
  have hp4 := hStep (call.infosPtr + 56 + 56 + 56) (by omega)
  have hp5 := hStep (call.infosPtr + 56 + 56 + 56 + 56) (by omega)
  have hWrSlot (oj : Fin 10) (ci : Fin 7) (pI : Ptr) (hEqK : key = k oj)
      (hKm : (cpiMetas[ci.val]'(by omega)).key = k oj) (hMWc : metaIsWritable cpiMetas (k oj) = true)
      (hIn : mk pI oj ∈ (call.inv u).infos) (hW : cpiMetaAllowsWrite u.mem (call.inv u) (mk pI oj) = true)
      (hL : cs2'.readU64 (accPtr ACC_MEM_LO cSpecs ci.val + ABI.accDataLenOffset) =
        (oSpecs[oj.val]'(by omega)).dataLen ∧ (oSpecs[oj.val]'(by omega)).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
      (hProp :
        (∀ d, d < 32 → commitCpiCalleeWritable u.mem (call.inv u) cs'
          (AccountView.ownerPtr (accPtr ACC_MEM_LO oSpecs oj.val) + UInt64.ofNat d) =
          cs'.mem (accPtr ACC_MEM_LO cSpecs ci.val + ABI.accOwnerOffset + UInt64.ofNat d)) ∧
        memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs')
          (accPtr ACC_MEM_LO oSpecs oj.val + ABI.accLamportsOffset) =
          cs'.readU64 (accPtr ACC_MEM_LO cSpecs ci.val + ABI.accLamportsOffset) ∧
        (∀ d, d < 8 → commitCpiCalleeWritable u.mem (call.inv u) cs'
          (accPtr ACC_MEM_LO oSpecs oj.val + ABI.accLamportsOffset + 8 + UInt64.ofNat d) =
          cs'.mem (accPtr ACC_MEM_LO cSpecs ci.val + ABI.accDataLenOffset + UInt64.ofNat d)) ∧
        (∀ d, d < 8 → commitCpiCalleeWritable u.mem (call.inv u) cs' (pI + 16 + UInt64.ofNat d) =
          cs'.mem (accPtr ACC_MEM_LO cSpecs ci.val + ABI.accDataLenOffset + UInt64.ofNat d)) ∧
        (∀ d, d < (oSpecs[oj.val]'(by omega)).dataLen.toNat →
          commitCpiCalleeWritable u.mem (call.inv u) cs'
            (AccountView.dataPtr (accPtr ACC_MEM_LO oSpecs oj.val) + UInt64.ofNat d) =
          cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO cSpecs ci.val) + UInt64.ofNat d)))
      (hS : pI.toNat + 56 ≤ STACK_MEM_HI.toNat) :
      (commitTx c metas sg cpiEnd).accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key := by
    subst hEqK
    have hWExp : cpiMetaAllowsWrite u.mem (call.inv u)
        (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO (txAccSpecs c metas sg) oj.val)) = true := by
      change cpiMetaAllowsWrite u.mem (call.inv u)
        (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO oSpecs oj.val)) = true
      rw [expectedInfo_eq_mkInfo (hOB oj).2.2]
      exact hW
    rw [commitTx_writable_at_slot c metas sg cpiEnd
        (metaIsWritable_of_cpiMetaAllowsWrite bounds (by omega) (hNd oj) hPrivInv hWExp) (by omega) rfl (hNd oj),
      commitTx_writable_at_slot cMid cpiMetas [k j2] cs2' hMWc (by omega) hKm (hCNd ci), hExEq oj]
    exact congrArg some (readChainAcct_committed_slot hMem2 hL.1 hL.2 hIn hW hEndMem hProp hS (hOB oj).2.1
      (hCB ci oj hKm))
  by_cases hk3 : key = k j0
  · exact hWrSlot j0 0 call.infosPtr hk3 rfl (by simp [cpiMetas, metaIsWritable])
      (by simp [hInfosMk]) (hWrM 0 true rfl) hLens.1 hSum.1 (by omega)
  · by_cases hk4 : key = k j1
    · exact hWrSlot j1 1 (call.infosPtr + 56) hk4 rfl (by simp [cpiMetas, metaIsWritable])
        (by simp [hInfosMk]) (hWrM 1 true rfl) hLens.2.1 hSum.2.1 (by omega)
    · by_cases hk5 : key = k j3
      · exact hWrSlot j3 3 (call.infosPtr + 56 + 56 + 56) hk5 rfl (by simp [cpiMetas, metaIsWritable])
          (by simp [hInfosMk]) (hWrM 3 true rfl) hLens.2.2.1 hSum.2.2.1 (by omega)
      · by_cases hk7 : key = k j5
        · exact hWrSlot j5 5 (call.infosPtr + 56 + 56 + 56 + 56 + 56) hk7 rfl (by simp [cpiMetas, metaIsWritable])
            (by simp [hInfosMk]) (hWrM 5 true rfl) hLens.2.2.2 hSum.2.2.2.1 (by omega)
        · exact gen7_other_key bounds hLen hNd hFr hHi hWire.above hEndMem hSum.2.2.2.2 hk3 hk4 hk5 hk7

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpi7Commit."
end Percolator.Verify.AbstractLinkedCpi7Commit
