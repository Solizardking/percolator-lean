import Percolator.Verify.TypedAuthenticLinkedCommitOther

/-!
Master `.committed`-mode 7-account Core CPI commit equivalence theorem:
for EVERY account `key : Pubkey`, committing the outer module post-state `cpiEnd` on `(c, metas, sg)`
produces the EXACT same `Option ChainAcct` as committing the replayed inner `Core.VaultOps`
post-state `cs2'` on `(cMid, cpiMetas, [k j2])`!
-/
namespace Percolator.Verify.TypedAuthenticLinkedCommit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticLinkedMarshal Percolator.Verify.TypedAuthenticLinkedMemEq
open Percolator.Verify.TypedAuthenticLinkedCommitPrims Percolator.Verify.TypedAuthenticLinkedCommit7
open Percolator.Verify.TypedAuthenticLinkedCommitSlot Percolator.Verify.TypedAuthenticLinkedCommitWriteback
open Percolator.Verify.TypedAuthenticLinkedCommitOther

/-- Master `.committed`-mode 7-account Core CPI commit equivalence theorem:
for EVERY `key : Pubkey`, `(commitTx c metas sg cpiEnd).accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key`. -/
theorem committed_cpi7_commit_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler}
    {cpiStart u cpiEnd cs' cs2' : SvmState} {call : CpiCallArgs} {buf : Ptr} {j2 : Fin 10}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hJ2 : j2.val ≠ 3 ∧ j2.val ≠ 4 ∧ j2.val ≠ 5 ∧ j2.val ≠ 6 ∧ j2.val ≠ 7 ∧ j2.val ≠ 8)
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
      CpiInvokeSpec cpiStart u call (accPtr ACC_MEM_LO specs 9) ⟨buf + 544, 9⟩
        [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0),
         (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
         (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
         (accPtr ACC_MEM_LO specs 8, 0, 0)]
        [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
         accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
         accPtr ACC_MEM_LO specs 8])
    (hPrivStart : cpiStart.callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).callerSlotPrivileges)
    (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
    (hLenI : (call.inv u).infos.length = 7)
    (hInfosEq : (call.inv u).infos = expectedCpiInfosList cpiStart call.infosPtr
      [accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3, accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4,
       accPtr ACC_MEM_LO (txAccSpecs c metas sg) j2.val, accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5,
       accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6, accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7,
       accPtr ACC_MEM_LO (txAccSpecs c metas sg) 8])
    (hWrIdx : ∀ (idx : Fin 7) (hIdx : idx.val < (call.inv u).infos.length),
      cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[idx.val]'hIdx) =
        (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5))
    (hSpecsEq : let cMid := commitTx c metas sg cpiStart
      let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
      let cpiMetas : List TxAccMeta :=
        [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
      cpiCalleeAccSpecs u.mem (call.inv u) = txAccSpecs cMid cpiMetas [k j2])
    (hAgB : let cMid := commitTx c metas sg cpiStart
      let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
      let cpiMetas : List TxAccMeta :=
        [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
      AgaveTxBounds cMid cpiMetas [k j2] ByteArray.empty)
    (hMem2 : cs2'.mem = cs'.mem)
    (hEndMem : ∀ a : UInt64, cpiEnd.mem a =
      if cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem (call.inv u) cs') (call.inv u) a .committed then
        commitCpiCalleeWritable u.mem (call.inv u) cs' a
      else u.mem a)
    (hLens : Cpi7LensPreserved c metas sg hLen j2 cpiStart cs2') (key : Pubkey) :
    let cMid := commitTx c metas sg cpiStart
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
    (commitTx c metas sg cpiEnd).accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key := by
  intro cMid k cpiMetas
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
  have hNodupK : ([k 3, k 4, k j2, k 5, k 6, k 7, k 8]).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨hNe 3 4 (by decide), hNe 3 j2 (by omega), hNe 3 5 (by decide), hNe 3 6 (by decide),
        hNe 3 7 (by decide), hNe 3 8 (by decide)⟩,
      ⟨hNe 4 j2 (by omega), hNe 4 5 (by decide), hNe 4 6 (by decide), hNe 4 7 (by decide), hNe 4 8 (by decide)⟩,
      ⟨hNe j2 5 (by omega), hNe j2 6 (by omega), hNe j2 7 (by omega), hNe j2 8 (by omega)⟩,
      ⟨hNe 5 6 (by decide), hNe 5 7 (by decide), hNe 5 8 (by decide)⟩,
      ⟨hNe 6 7 (by decide), hNe 6 8 (by decide)⟩, hNe 7 8 (by decide)⟩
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
      [mk call.infosPtr 3, mk (call.infosPtr + 56) 4, mk (call.infosPtr + 56 + 56) j2,
       mk (call.infosPtr + 56 + 56 + 56) 5, mk (call.infosPtr + 56 + 56 + 56 + 56) 6,
       mk (call.infosPtr + 56 + 56 + 56 + 56 + 56) 7, mk (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) 8] := by
    have hEq' : (call.inv u).infos = expectedCpiInfosList cpiStart call.infosPtr
        [accPtr ACC_MEM_LO oSpecs 3, accPtr ACC_MEM_LO oSpecs 4, accPtr ACC_MEM_LO oSpecs j2.val,
         accPtr ACC_MEM_LO oSpecs 5, accPtr ACC_MEM_LO oSpecs 6, accPtr ACC_MEM_LO oSpecs 7,
         accPtr ACC_MEM_LO oSpecs 8] := hInfosEq
    rw [hEq']
    dsimp only [expectedCpiInfosList]
    have hL3 : cpiStart.readU64 (accPtr ACC_MEM_LO oSpecs 3 + ABI.accDataLenOffset) =
        (oSpecs[3]'(by omega)).dataLen := (hOB 3).2.2
    have hL4 : cpiStart.readU64 (accPtr ACC_MEM_LO oSpecs 4 + ABI.accDataLenOffset) =
        (oSpecs[4]'(by omega)).dataLen := (hOB 4).2.2
    have hL5 : cpiStart.readU64 (accPtr ACC_MEM_LO oSpecs 5 + ABI.accDataLenOffset) =
        (oSpecs[5]'(by omega)).dataLen := (hOB 5).2.2
    have hL6 : cpiStart.readU64 (accPtr ACC_MEM_LO oSpecs 6 + ABI.accDataLenOffset) =
        (oSpecs[6]'(by omega)).dataLen := (hOB 6).2.2
    have hL7 : cpiStart.readU64 (accPtr ACC_MEM_LO oSpecs 7 + ABI.accDataLenOffset) =
        (oSpecs[7]'(by omega)).dataLen := (hOB 7).2.2
    have hL8 : cpiStart.readU64 (accPtr ACC_MEM_LO oSpecs 8 + ABI.accDataLenOffset) =
        (oSpecs[8]'(by omega)).dataLen := (hOB 8).2.2
    rw [expectedInfo_eq_mkInfo hL3, expectedInfo_eq_mkInfo hL4, expectedInfo_eq_mkInfo (hOB j2).2.2,
      expectedInfo_eq_mkInfo hL5, expectedInfo_eq_mkInfo hL6, expectedInfo_eq_mkInfo hL7, expectedInfo_eq_mkInfo hL8]
    rfl
  have hWrM (idx : Fin 7) (b : Bool) (hB : (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5) = b) :
      cpiMetaAllowsWrite u.mem (call.inv u) ([mk call.infosPtr 3, mk (call.infosPtr + 56) 4,
        mk (call.infosPtr + 56 + 56) j2, mk (call.infosPtr + 56 + 56 + 56) 5,
        mk (call.infosPtr + 56 + 56 + 56 + 56) 6, mk (call.infosPtr + 56 + 56 + 56 + 56 + 56) 7,
        mk (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) 8][idx.val]'idx.isLt) = b := by
    have h := hWrIdx idx (by omega)
    simp only [hInfosMk] at h
    exact h.trans hB
  have hW0' : cpiMetaAllowsWrite u.mem (call.inv u) (mk call.infosPtr 3) = true := hWrM 0 true rfl
  have hW1' : cpiMetaAllowsWrite u.mem (call.inv u) (mk (call.infosPtr + 56) 4) = true := hWrM 1 true rfl
  have hW2' : cpiMetaAllowsWrite u.mem (call.inv u) (mk (call.infosPtr + 56 + 56) j2) = false := hWrM 2 false rfl
  have hW3' : cpiMetaAllowsWrite u.mem (call.inv u) (mk (call.infosPtr + 56 + 56 + 56) 5) = true := hWrM 3 true rfl
  have hW4' : cpiMetaAllowsWrite u.mem (call.inv u) (mk (call.infosPtr + 56 + 56 + 56 + 56) 6) = false :=
    hWrM 4 false rfl
  have hW5' : cpiMetaAllowsWrite u.mem (call.inv u) (mk (call.infosPtr + 56 + 56 + 56 + 56 + 56) 7) = true :=
    hWrM 5 true rfl
  have hW6' : cpiMetaAllowsWrite u.mem (call.inv u) (mk (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) 8) = false :=
    hWrM 6 false rfl
  have hSum := cpi7_writeback_summary hMem2 hRes hInfosMk hSpecsEq hCL hCNd
    ⟨hW0', hW1', hW2', hW3', hW4', hW5', hW6'⟩ hWire.infosEnd
    ⟨⟨(hOB 3).1, (hOB 3).2.1⟩, ⟨(hOB 4).1, (hOB 4).2.1⟩, ⟨(hOB 5).1, (hOB 5).2.1⟩, ⟨(hOB 7).1, (hOB 7).2.1⟩⟩
    ⟨hCB 0 3 rfl, hCB 1 4 rfl, hCB 3 5 rfl, hCB 5 7 rfl⟩
    ⟨hODisj 3 4 (by decide), hODisj 3 5 (by decide), hODisj 3 7 (by decide),
     hODisj 4 5 (by decide), hODisj 4 7 (by decide), hODisj 5 7 (by decide)⟩ hLens
  have hPrivInv : (call.inv u).callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).callerSlotPrivileges :=
    hWire.privileges.trans hPrivStart
  have hExEq (j : Fin 10) : (cMid.acctOrEmpty (k j)).executable = (c.acctOrEmpty (k j)).executable := by
    have hE1 := (hAgree j).2.2.2.2.2.1
    have hE2 := (txAccSpecs_nonDup_fields c metas sg (by omega) (hNd j)).2.2.2.2.2.1
    rw [hE1, hE2]
    cases (c.acctOrEmpty (k j)).executable
    · rfl
    · rfl
  have hStackEnd : call.infosPtr.toNat + 56 * 7 ≤ STACK_MEM_HI.toNat := hWire.infosEnd
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hp1 : (call.infosPtr + 56).toNat = call.infosPtr.toNat + 56 := u64_add_toNat_noWrap (by omega)
  have hp2 : (call.infosPtr + 56 + 56).toNat = call.infosPtr.toNat + 112 := by
    rw [u64_add_toNat_noWrap (by omega), hp1, h56]
  have hp3 : (call.infosPtr + 56 + 56 + 56).toNat = call.infosPtr.toNat + 168 := by
    rw [u64_add_toNat_noWrap (by omega), hp2, h56]
  have hp4 : (call.infosPtr + 56 + 56 + 56 + 56).toNat = call.infosPtr.toNat + 224 := by
    rw [u64_add_toNat_noWrap (by omega), hp3, h56]
  have hp5 : (call.infosPtr + 56 + 56 + 56 + 56 + 56).toNat = call.infosPtr.toNat + 280 := by
    rw [u64_add_toNat_noWrap (by omega), hp4, h56]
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
  by_cases hk3 : key = k 3
  · exact hWrSlot 3 0 call.infosPtr hk3 rfl (by simp [cpiMetas, metaIsWritable])
      (by
        rw [hInfosMk]
        exact List.mem_cons_self) hW0' hLens.1 hSum.1 (by omega)
  · by_cases hk4 : key = k 4
    · exact hWrSlot 4 1 (call.infosPtr + 56) hk4 rfl (by simp [cpiMetas, metaIsWritable])
        (by
          rw [hInfosMk]
          exact List.mem_cons_of_mem _ List.mem_cons_self) hW1' hLens.2.1 hSum.2.1 (by omega)
    · by_cases hk5 : key = k 5
      · exact hWrSlot 5 3 (call.infosPtr + 56 + 56 + 56) hk5 rfl (by simp [cpiMetas, metaIsWritable])
          (by
            rw [hInfosMk]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          hW3' hLens.2.2.1 hSum.2.2.1 (by omega)
      · by_cases hk7 : key = k 7
        · exact hWrSlot 7 5 (call.infosPtr + 56 + 56 + 56 + 56 + 56) hk7 rfl (by simp [cpiMetas, metaIsWritable])
            (by
              rw [hInfosMk]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
            hW5' hLens.2.2.2 hSum.2.2.2.1 (by omega)
        · exact committed_cpi7_other_key bounds hLen hNd hFr hHi hWire.above hEndMem hSum.2.2.2.2 hk3 hk4 hk5 hk7

#print axioms committed_cpi7_commit_eq
end Percolator.Verify.TypedAuthenticLinkedCommit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedCommit."
