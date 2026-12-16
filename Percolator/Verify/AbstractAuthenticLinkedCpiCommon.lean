import Percolator.Verify.AbstractAuthenticLinkedMidInv

/-!
Common 7-account Core CPI post-state extraction (`cpi7_common_facts`): derives `k 3 = w.dexKey`,
`k 7 = w.vaultKey`, `(c.acctOrEmpty (k 5)).owner = splTokenProgId`, `Cpi7LensPreserved`, and exact
post-`Market` update on `commitTx cMid cpiMetas [k j2] cs2'`.
-/
namespace Percolator.Verify.AbstractAuthenticLinkedCpiCommon

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedVaultWire
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedCommitPrims Percolator.Verify.AbstractAuthenticLinkedCommitOther
open Percolator.Verify.AbstractAuthenticLinkedCommitWriteback Percolator.Verify.AbstractAuthenticLinkedMidInv

private theorem cpi7_slot_len_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {cpiStart cs2' : SvmState}
    {j2 : Fin 10} (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (oj : Fin 10) (ci : Fin 7) {sz : Nat} {a' : ChainAcct}
    (hSzLe : sz ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hKm : (([⟨(metas[3]'(by omega)).key, true⟩, ⟨(metas[4]'(by omega)).key, true⟩,
        ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[5]'(by omega)).key, true⟩,
        ⟨(metas[6]'(by omega)).key, false⟩, ⟨(metas[7]'(by omega)).key, true⟩,
        ⟨(metas[8]'(by omega)).key, false⟩] : List TxAccMeta)[ci.val]'ci.isLt).key =
      (metas[oj.val]'(Nat.lt_of_lt_of_le oj.isLt hLen)).key)
    (hMW : metaIsWritable [⟨(metas[3]'(by omega)).key, true⟩, ⟨(metas[4]'(by omega)).key, true⟩,
        ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[5]'(by omega)).key, true⟩,
        ⟨(metas[6]'(by omega)).key, false⟩, ⟨(metas[7]'(by omega)).key, true⟩,
        ⟨(metas[8]'(by omega)).key, false⟩] (metas[oj.val]'(Nat.lt_of_lt_of_le oj.isLt hLen)).key = true)
    (hCNd : ((txAccSpecs (commitTx c metas sg cpiStart)
        [⟨(metas[3]'(by omega)).key, true⟩, ⟨(metas[4]'(by omega)).key, true⟩,
         ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[5]'(by omega)).key, true⟩,
         ⟨(metas[6]'(by omega)).key, false⟩, ⟨(metas[7]'(by omega)).key, true⟩,
         ⟨(metas[8]'(by omega)).key, false⟩]
        [(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key])[ci.val]'(by
      rw [txAccSpecs_length]
      exact ci.isLt)).isDup = false)
    (hMidSz : ((commitTx c metas sg cpiStart).acctOrEmpty
      (metas[oj.val]'(Nat.lt_of_lt_of_le oj.isLt hLen)).key).data.size = sz)
    (hPost : (commitTx (commitTx c metas sg cpiStart)
        [⟨(metas[3]'(by omega)).key, true⟩, ⟨(metas[4]'(by omega)).key, true⟩,
         ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[5]'(by omega)).key, true⟩,
         ⟨(metas[6]'(by omega)).key, false⟩, ⟨(metas[7]'(by omega)).key, true⟩,
         ⟨(metas[8]'(by omega)).key, false⟩]
        [(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key] cs2').accts
      (metas[oj.val]'(Nat.lt_of_lt_of_le oj.isLt hLen)).key = some a')
    (hPostSz : a'.data.size = sz) :
    let cMid := commitTx c metas sg cpiStart
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
    let cSpecs := txAccSpecs cMid cpiMetas [k j2]
    let oSpecs := txAccSpecs c metas sg
    cs2'.readU64 (accPtr ACC_MEM_LO cSpecs ci.val + ABI.accDataLenOffset) =
      (oSpecs[oj.val]'(txAccSpecs_length c metas sg ▸ Nat.lt_of_lt_of_le oj.isLt hLen)).dataLen ∧
    (oSpecs[oj.val]'(txAccSpecs_length c metas sg ▸ Nat.lt_of_lt_of_le oj.isLt hLen)).dataLen ≤
      MAX_ACCOUNT_DATA_LEN := by
  intro cMid k cpiMetas cSpecs oSpecs
  have hAg := AbstractAuthenticLinkedMarshal.cMid_slot_agree bounds hLen hNd hW0 hW1 hFr oj
  have hOSz : (oSpecs[oj.val]'(txAccSpecs_length c metas sg ▸ Nat.lt_of_lt_of_le oj.isLt hLen)).dataLen.toNat = sz :=
    hAg.2.2.2.1.symm.trans hMidSz
  have hCom := commitTx_writable_at_slot cMid cpiMetas [k j2] cs2' hMW ci.isLt hKm hCNd
  have hEq : a' = readChainAcctFromSlot cs2' (k oj) (accPtr ACC_MEM_LO cSpecs ci.val)
      (cMid.acctOrEmpty (k oj)).executable := Option.some.inj (hPost.symm.trans hCom)
  rw [hEq, readChainAcctFromSlot_size] at hPostSz
  exact ⟨UInt64.toNat_inj.mp (hPostSz.trans hOSz.symm), UInt64.le_iff_toNat_le.mpr (by omega)⟩

theorem cpi7_common_facts {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId : Pubkey} {hCpi : VerifyCpiHandler} {cpiStart cs2' : SvmState}
    {j2 : Fin 10} {amt : UInt64} {op : UInt8} {src dst : Fin 7} {du : Dex → Dex} {mu : Market → Market}
    {mPre : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hJ2 : j2.val ≠ 3 ∧ j2.val ≠ 4 ∧ j2.val ≠ 5 ∧ j2.val ≠ 6 ∧ j2.val ≠ 7 ∧ j2.val ≠ 8)
    (hFr : MemStackOr (serializeLinkedCoreTx w.progId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hInvMid : w.Inv (commitTx c metas sg cpiStart))
    (hMktPre : c.accts (metas[4]'(by omega)).key = some mPre) (hMktDex : (mktOf mPre).dex = w.dexKey)
    (hSD : (src = 3 ∧ dst = 5) ∨ (src = 5 ∧ dst = 3))
    (b : TxSlotBundle (commitTx c metas sg cpiStart)
      [⟨(metas[3]'(by omega)).key, true⟩, ⟨(metas[4]'(by omega)).key, true⟩,
       ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[5]'(by omega)).key, true⟩,
       ⟨(metas[6]'(by omega)).key, false⟩, ⟨(metas[7]'(by omega)).key, true⟩,
       ⟨(metas[8]'(by omega)).key, false⟩]
      [(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key]
      (ByteArray.mk (#[op] ++ (u64ToLeBytes amt).toArray)) w.progId 7)
    (hAuth : Authorization b vaultSlots)
    (hLink : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0)
    (hPre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (hPost : PostGen (svm_codec Market) b src dst 4 amt du mu defaultCpiHandler cs2') :
    let cMid := commitTx c metas sg cpiStart
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
    let cCore := commitTx cMid cpiMetas [k j2] cs2'
    k 3 = w.dexKey ∧ k 7 = w.vaultKey ∧ (c.acctOrEmpty (k 5)).owner = splTokenProgId ∧
    Cpi7LensPreserved c metas sg hLen j2 cpiStart cs2' ∧
    ∃ mPost, cCore.accts (k 4) = some mPost ∧ mPost.owner = mPre.owner ∧ mPost.data.size = mPre.data.size ∧
      mktOf mPost = mu (mktOf mPre) ∧
      (∀ dPre dPost, c.accts w.dexKey = some dPre → cCore.accts (k 3) = some dPost →
        dexOf dPost = du (dexOf dPre)) := by
  intro cMid k cpiMetas cCore
  have hNe (i j : Fin 10) (hne : i.val ≠ j.val) : k i ≠ k j :=
    txAccSpecs_nonDup_key_ne c metas sg (Nat.lt_of_lt_of_le i.isLt hLen) (Nat.lt_of_lt_of_le j.isLt hLen)
      hne (hNd i) (hNd j)
  have hNodup : (cpiMetas.map TxAccMeta.key).Nodup := by
    simp only [cpiMetas, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hNe 3 4 (by decide), hNe 3 j2 (Ne.symm hJ2.1), hNe 3 5 (by decide), hNe 3 6 (by decide),
      hNe 3 7 (by decide), hNe 3 8 (by decide)⟩,
      ⟨hNe 4 j2 (Ne.symm hJ2.2.1), hNe 4 5 (by decide), hNe 4 6 (by decide), hNe 4 7 (by decide),
        hNe 4 8 (by decide)⟩,
      ⟨hNe j2 5 hJ2.2.2.1, hNe j2 6 hJ2.2.2.2.1, hNe j2 7 hJ2.2.2.2.2.1, hNe j2 8 hJ2.2.2.2.2.2⟩,
      ⟨hNe 5 6 (by decide), hNe 5 7 (by decide), hNe 5 8 (by decide)⟩,
      ⟨hNe 6 7 (by decide), hNe 6 8 (by decide)⟩, hNe 7 8 (by decide), not_false⟩
  have hCNd (ci : Fin 7) :
      ((txAccSpecs cMid cpiMetas [k j2])[ci.val]'(txAccSpecs_length cMid cpiMetas [k j2] ▸ ci.isLt)).isDup =
        false := by
    have hEq := AbstractAuthenticLinkedMemEq.txAccSpecs_of_nodup cMid cpiMetas [k j2] [] cpiMetas hNodup
    change ((txAccSpecsAux cMid cpiMetas [k j2] [] cpiMetas)[ci.val]'_).isDup = false
    simp only [hEq, List.getElem_map]
  obtain ⟨mMid, hmMid, hmOwn, hmDat, _⟩ :=
    (cMid_accts_other bounds hLen hNd hFr (hNe 4 0 (by decide)) (hNe 4 1 (by decide))).1 mPre hMktPre
  have hB1Eq : b.acct 1 = mMid := acctOrEmpty_eq_of_lookup hmMid
  have hStRd : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hK3 : k 3 = w.dexKey := by
    have h1 : (mktOf mMid).dex = k 3 := by
      change (Market.readBytes mMid.data).dex = b.key 0
      rw [← hB1Eq, hStRd, hLink]
    rw [← h1]
    exact (congrArg (fun d => (Market.readBytes d).dex) hmDat).trans hMktDex
  obtain ⟨dA, vA, hdA, _, hVk, _, hvA, hVi, _, _, _, _, _, _⟩ := id hInvMid
  have hB0Eq : b.acct 0 = dA := acctOrEmpty_eq_of_lookup (by
    change cMid.accts (k 3) = some dA
    rw [hK3]
    exact hdA)
  have hK7 : k 7 = w.vaultKey := by
    have hV : b.key 5 = (Dex.read b.sPre (b.dataPtr 0)).vaultPda := hAuth.vault
    change k 7 = _ at hV
    rw [hV, ← hPre.dexRead, hB0Eq]
    exact hVk
  have hB5Eq : b.acct 5 = vA := acctOrEmpty_eq_of_lookup (by
    change cMid.accts (k 7) = some vA
    rw [hK7]
    exact hvA)
  have hTok : b.key 6 = splTokenProgId := hAuth.vaultOwner.symm.trans (by
    change (b.acct 5).owner = splTokenProgId
    rw [hB5Eq, hVi.1])
  have hSpl := hPost.spl hTok
  obtain ⟨d', hd', _, hdSz', hdR'⟩ := hPost.dexCommit
  obtain ⟨mPost, hmPost, hmPostO, hmPostS, hmPostR⟩ := hPost.stateCommit
  have hmPostR' : Market.readBytes mPost.data = mu (Market.readBytes (b.acct 1).data) := hmPostR
  obtain ⟨s', hs', _, hsSz', _⟩ := hSpl.srcCommit
  obtain ⟨t', ht', _, htSz', _⟩ := hSpl.dstCommit
  have h5_7 : (b.acct 3).owner = splTokenProgId ∧ (b.acct 3).data.size = 165 ∧ (b.acct 5).data.size = 165 ∧
      (∃ a3, cCore.accts (k 5) = some a3 ∧ a3.data.size = 165) ∧
      (∃ a5, cCore.accts (k 7) = some a5 ∧ a5.data.size = 165) := by
    rcases hSD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hSpl.srcOwner, hSpl.srcSize, hSpl.dstSize, ⟨s', hs', hsSz'⟩, ⟨t', ht', htSz'⟩⟩
    · exact ⟨hSpl.dstOwner, hSpl.dstSize, hSpl.srcSize, ⟨t', ht', htSz'⟩, ⟨s', hs', hsSz'⟩⟩
  obtain ⟨hOwn5Mid, hSz5Mid, hSz7Mid, ⟨a3, ha3, ha3Sz⟩, ⟨a5, ha5, ha5Sz⟩⟩ := h5_7
  have hOwn5C : (c.acctOrEmpty (k 5)).owner = splTokenProgId := by
    have hO := cMid_accts_other bounds hLen hNd hFr (hNe 5 0 (by decide)) (hNe 5 1 (by decide))
    cases hc5 : c.accts (k 5) with
    | none =>
      have hP : cMid.accts (k 5) = some (cMid.acctOrEmpty (k 5)) := present_of_data_size_pos (by
        change 0 < (b.acct 3).data.size
        rw [hSz5Mid]
        decide)
      exact absurd ((hO.2 hc5 _ hP).2.symm.trans hSz5Mid) (by decide)
    | some a5c =>
      obtain ⟨a5m, ha5m, ho5m, _, _⟩ := hO.1 a5c hc5
      have hEq : b.acct 3 = a5m := acctOrEmpty_eq_of_lookup ha5m
      rw [acctOrEmpty_eq_of_lookup hc5, ← ho5m, ← hEq, hOwn5Mid]
  have hMW (m : TxAccMeta) (hm : m ∈ cpiMetas) (hw : m.isWritable = true) : metaIsWritable cpiMetas m.key = true :=
    List.any_eq_true.mpr ⟨m, hm, by simp [hw]⟩
  have hLens : Cpi7LensPreserved c metas sg hLen j2 cpiStart cs2' :=
    ⟨cpi7_slot_len_eq bounds hLen hNd hW0 hW1 hFr 3 0 (by decide : Dex.size.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k 3, true⟩ (by simp [cpiMetas]) rfl) (hCNd 0) hPre.dexSize hd' (hdSz'.trans hPre.dexSize),
     cpi7_slot_len_eq bounds hLen hNd hW0 hW1 hFr 4 1 (by decide : Market.size.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k 4, true⟩ (by simp [cpiMetas]) rfl) (hCNd 1) hPre.stSize hmPost (hmPostS.trans hPre.stSize),
     cpi7_slot_len_eq bounds hLen hNd hW0 hW1 hFr 5 3 (by decide : 165 ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k 5, true⟩ (by simp [cpiMetas]) rfl) (hCNd 3) hSz5Mid ha3 ha3Sz,
     cpi7_slot_len_eq bounds hLen hNd hW0 hW1 hFr 7 5 (by decide : 165 ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k 7, true⟩ (by simp [cpiMetas]) rfl) (hCNd 5) hSz7Mid ha5 ha5Sz⟩
  refine ⟨hK3, hK7, hOwn5C, hLens, mPost, hmPost, hmPostO.trans (by rw [hB1Eq, hmOwn]),
    hmPostS.trans (by rw [hB1Eq, hmDat]), ?_, fun dPre dPost hDPre hDPost => ?_⟩
  · change Market.readBytes mPost.data = mu (Market.readBytes mPre.data)
    rw [hmPostR', hB1Eq, hmDat]
  · obtain ⟨dMid, hdMid, _, hdMidDat, _⟩ :=
      (cMid_accts_other bounds hLen hNd hFr (hNe 3 0 (by decide)) (hNe 3 1 (by decide))).1 dPre
        (hK3.symm ▸ hDPre)
    have hdEq : dPost = d' := Option.some.inj (hDPost.symm.trans hd')
    have hdMidEq : dA = dMid := Option.some.inj (hdA.symm.trans (hK3 ▸ hdMid))
    change Dex.readBytes dPost.data = du (Dex.readBytes dPre.data)
    rw [hdEq, hdR', hB0Eq, hdMidEq, hdMidDat]

end Percolator.Verify.AbstractAuthenticLinkedCpiCommon
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticLinkedCpiCommon."
