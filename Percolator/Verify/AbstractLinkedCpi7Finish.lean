import Percolator.Verify.AbstractLinkedCpi7Commit
import Percolator.Verify.AbstractInsLinkedCpiRefine

/-!
Slot-generic 7-account linked Core CPI: lens discharge (Issue #176).

`gen7_finish` is `AbstractInsLinkedCpiRefine.cpi7_finish` for seven pairwise distinct outer slots and for any
state codec at CPI position 1 (a `Market` for the pool ops, a `PortfolioHeader` for the collateral ops). From
the top-level Core handler facts `PreGen` / `PostGen` on the pre-CPI commit `cMid` it discharges `Gen7Lens`,
so the committed chain after the CPI equals the top-level Core commit pointwise.
-/
namespace Percolator.Verify.AbstractLinkedCpi7Finish

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedVaultWire
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedCommitOther
open Percolator.Verify.AbstractAuthenticLinkedMidInv
open Percolator.Verify.AbstractAuthenticLinkedCommitPrims Percolator.Verify.AbstractAuthenticLinkedCommitWriteback
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractLinkedCpi7Bridge
open Percolator.Verify.AbstractLinkedCpi7Other

/-- Data-length lens of one CPI-writable slot (slot-generic copy of the private `cpi7_slot_len_eq`). -/
private theorem gen7_slot_len_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {cpiStart cs2' : SvmState}
    {j0 j1 j2 j3 j4 j5 j6 : Fin 10} (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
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
    (hKm : (([⟨(metas[j0.val]'(by omega)).key, true⟩, ⟨(metas[j1.val]'(by omega)).key, true⟩,
        ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[j3.val]'(by omega)).key, true⟩,
        ⟨(metas[j4.val]'(by omega)).key, false⟩, ⟨(metas[j5.val]'(by omega)).key, true⟩,
        ⟨(metas[j6.val]'(by omega)).key, false⟩] : List TxAccMeta)[ci.val]'ci.isLt).key =
      (metas[oj.val]'(Nat.lt_of_lt_of_le oj.isLt hLen)).key)
    (hMW : metaIsWritable [⟨(metas[j0.val]'(by omega)).key, true⟩, ⟨(metas[j1.val]'(by omega)).key, true⟩,
        ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[j3.val]'(by omega)).key, true⟩,
        ⟨(metas[j4.val]'(by omega)).key, false⟩, ⟨(metas[j5.val]'(by omega)).key, true⟩,
        ⟨(metas[j6.val]'(by omega)).key, false⟩] (metas[oj.val]'(Nat.lt_of_lt_of_le oj.isLt hLen)).key = true)
    (hCNd : ((txAccSpecs (commitTx c metas sg cpiStart)
        [⟨(metas[j0.val]'(by omega)).key, true⟩, ⟨(metas[j1.val]'(by omega)).key, true⟩,
         ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[j3.val]'(by omega)).key, true⟩,
         ⟨(metas[j4.val]'(by omega)).key, false⟩, ⟨(metas[j5.val]'(by omega)).key, true⟩,
         ⟨(metas[j6.val]'(by omega)).key, false⟩]
        [(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key])[ci.val]'(by
      rw [txAccSpecs_length]
      exact ci.isLt)).isDup = false)
    (hMidSz : ((commitTx c metas sg cpiStart).acctOrEmpty
      (metas[oj.val]'(Nat.lt_of_lt_of_le oj.isLt hLen)).key).data.size = sz)
    (hPost : (commitTx (commitTx c metas sg cpiStart)
        [⟨(metas[j0.val]'(by omega)).key, true⟩, ⟨(metas[j1.val]'(by omega)).key, true⟩,
         ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[j3.val]'(by omega)).key, true⟩,
         ⟨(metas[j4.val]'(by omega)).key, false⟩, ⟨(metas[j5.val]'(by omega)).key, true⟩,
         ⟨(metas[j6.val]'(by omega)).key, false⟩]
        [(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key] cs2').accts
      (metas[oj.val]'(Nat.lt_of_lt_of_le oj.isLt hLen)).key = some a')
    (hPostSz : a'.data.size = sz) :
    let cMid := commitTx c metas sg cpiStart
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k j0, true⟩, ⟨k j1, true⟩, ⟨k j2, false⟩, ⟨k j3, true⟩, ⟨k j4, false⟩, ⟨k j5, true⟩, ⟨k j6, false⟩]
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

/-- **Generic tail of the slot-generic 7-account CPI replay**: the lens holds, so the committed chain after
    the CPI equals the top-level Core commit pointwise, and every key outside the four CPI-writable accounts
    equals the pre-CPI commit. `hEq` is `gen7_commit_eq` with its lens open. -/
theorem gen7_finish {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {cpiStart cpiEnd cs2' : SvmState} {j0 j1 j2 j3 j4 j5 j6 : Fin 10}
    {op : UInt8} {amtIx amt : UInt64} {src dst : Fin 7} {du : Dex → Dex} {α : Type}
    {codec : TypedStructCodec α} {stSz : UInt64} {stMagic : UInt32} {mu : α → α}
    (hStSz : stSz.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hD : Distinct7 j0 j1 j2 j3 j4 j5 j6)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hSD : (src = 3 ∧ dst = 5) ∨ (src = 5 ∧ dst = 3))
    (b : TxSlotBundle (commitTx c metas sg cpiStart)
      [⟨(metas[j0.val]'(by omega)).key, true⟩, ⟨(metas[j1.val]'(by omega)).key, true⟩,
       ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[j3.val]'(by omega)).key, true⟩,
       ⟨(metas[j4.val]'(by omega)).key, false⟩, ⟨(metas[j5.val]'(by omega)).key, true⟩,
       ⟨(metas[j6.val]'(by omega)).key, false⟩]
      [(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key]
      (ByteArray.mk (#[op] ++ (u64ToLeBytes amtIx).toArray)) coreId 7)
    (hPre : PreGen codec b stSz stMagic)
    (hPost : PostGen codec b src dst 4 amt du mu defaultCpiHandler cs2')
    (hTok : b.key 6 = splTokenProgId)
    (hEq : Gen7Lens c metas sg hLen j0 j1 j2 j3 j4 j5 j6 cpiStart cs2' → ∀ key,
      (commitTx c metas sg cpiEnd).accts key = (commitTx (commitTx c metas sg cpiStart)
        [⟨(metas[j0.val]'(by omega)).key, true⟩, ⟨(metas[j1.val]'(by omega)).key, true⟩,
         ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[j3.val]'(by omega)).key, true⟩,
         ⟨(metas[j4.val]'(by omega)).key, false⟩, ⟨(metas[j5.val]'(by omega)).key, true⟩,
         ⟨(metas[j6.val]'(by omega)).key, false⟩]
        [(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key] cs2').accts key) :
    let cMid := commitTx c metas sg cpiStart
    let c' := commitTx c metas sg cpiEnd
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k j0, true⟩, ⟨k j1, true⟩, ⟨k j2, false⟩, ⟨k j3, true⟩, ⟨k j4, false⟩, ⟨k j5, true⟩, ⟨k j6, false⟩]
    (∀ key, c'.accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key) ∧
    (∀ key, key ≠ k j0 → key ≠ k j1 → key ≠ k j3 → key ≠ k j5 → c'.accts key = cMid.accts key) := by
  intro cMid c' k cpiMetas
  obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩,
    ⟨h45, h46⟩, h56⟩ := hD.ne
  have hNeK (i j : Fin 10) (hne : i.val ≠ j.val) : k i ≠ k j :=
    txAccSpecs_nonDup_key_ne c metas sg (Nat.lt_of_lt_of_le i.isLt hLen) (Nat.lt_of_lt_of_le j.isLt hLen)
      hne (hNd i) (hNd j)
  have hNodup : (cpiMetas.map TxAccMeta.key).Nodup := by
    simp only [cpiMetas, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hNeK j0 j1 h01, hNeK j0 j2 h02, hNeK j0 j3 h03, hNeK j0 j4 h04,
      hNeK j0 j5 h05, hNeK j0 j6 h06⟩,
      ⟨hNeK j1 j2 h12, hNeK j1 j3 h13, hNeK j1 j4 h14, hNeK j1 j5 h15,
        hNeK j1 j6 h16⟩,
      ⟨hNeK j2 j3 h23, hNeK j2 j4 h24, hNeK j2 j5 h25, hNeK j2 j6 h26⟩,
      ⟨hNeK j3 j4 h34, hNeK j3 j5 h35, hNeK j3 j6 h36⟩,
      ⟨hNeK j4 j5 h45, hNeK j4 j6 h46⟩, hNeK j5 j6 h56, not_false⟩
  have hCNd (ci : Fin 7) :
      ((txAccSpecs cMid cpiMetas [k j2])[ci.val]'(txAccSpecs_length cMid cpiMetas [k j2] ▸ ci.isLt)).isDup =
        false := by
    have hEqS := AbstractAuthenticLinkedMemEq.txAccSpecs_of_nodup cMid cpiMetas [k j2] [] cpiMetas hNodup
    change ((txAccSpecsAux cMid cpiMetas [k j2] [] cpiMetas)[ci.val]'_).isDup = false
    simp only [hEqS, List.getElem_map]
  have hSpl := hPost.spl hTok
  obtain ⟨d', hd', _, hdSz', _⟩ := hPost.dexCommit
  obtain ⟨mPost, hmPost, _, hmPostS, _⟩ := hPost.stateCommit
  obtain ⟨s', hs', _, hsSz', _⟩ := hSpl.srcCommit
  obtain ⟨t', ht', _, htSz', _⟩ := hSpl.dstCommit
  have h57 : (b.acct 3).data.size = 165 ∧ (b.acct 5).data.size = 165 ∧
      (∃ a3, (commitTx cMid cpiMetas [k j2] cs2').accts (k j3) = some a3 ∧ a3.data.size = 165) ∧
      (∃ a5, (commitTx cMid cpiMetas [k j2] cs2').accts (k j5) = some a5 ∧ a5.data.size = 165) := by
    rcases hSD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hSpl.srcSize, hSpl.dstSize, ⟨s', hs', hsSz'⟩, ⟨t', ht', htSz'⟩⟩
    · exact ⟨hSpl.dstSize, hSpl.srcSize, ⟨t', ht', htSz'⟩, ⟨s', hs', hsSz'⟩⟩
  obtain ⟨hSz5, hSz7, ⟨a3, ha3, ha3Sz⟩, ⟨a5, ha5, ha5Sz⟩⟩ := h57
  have hMW (m : TxAccMeta) (hm : m ∈ cpiMetas) (hw : m.isWritable = true) : metaIsWritable cpiMetas m.key = true :=
    List.any_eq_true.mpr ⟨m, hm, by simp [hw]⟩
  have hLens : Gen7Lens c metas sg hLen j0 j1 j2 j3 j4 j5 j6 cpiStart cs2' :=
    ⟨gen7_slot_len_eq bounds hLen hNd hW0 hW1 hFr j0 0 (by decide : Dex.size.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k j0, true⟩ (by simp [cpiMetas]) rfl) (hCNd 0) hPre.dexSize hd' (hdSz'.trans hPre.dexSize),
     gen7_slot_len_eq bounds hLen hNd hW0 hW1 hFr j1 1 hStSz
        rfl (hMW ⟨k j1, true⟩ (by simp [cpiMetas]) rfl) (hCNd 1) hPre.stSize hmPost (hmPostS.trans hPre.stSize),
     gen7_slot_len_eq bounds hLen hNd hW0 hW1 hFr j3 3 (by decide : 165 ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k j3, true⟩ (by simp [cpiMetas]) rfl) (hCNd 3) hSz5 ha3 ha3Sz,
     gen7_slot_len_eq bounds hLen hNd hW0 hW1 hFr j5 5 (by decide : 165 ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k j5, true⟩ (by simp [cpiMetas]) rfl) (hCNd 5) hSz7 ha5 ha5Sz⟩
  refine ⟨hEq hLens, fun key h3 h4 h5 h7 => ?_⟩
  rw [hEq hLens key]
  have hRO : metaIsWritable cpiMetas key = false := by
    unfold metaIsWritable
    simp [cpiMetas, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h7]
  exact commitTx_readOnly_eq cMid cpiMetas [k j2] cs2' hRO

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpi7Finish."
end Percolator.Verify.AbstractLinkedCpi7Finish
