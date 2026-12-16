import Percolator.Verify.AbstractAuthenticLinkedCpiPost
import Percolator.Verify.AbstractCorePoolOps
import LeanSVM.Verify.Hygiene

/-!
`AbsRel`-level replay of the `InsuranceModule` 7-account linked Core pool CPI (Issue #176).

Shared pieces of the replay with no `TypedWorld` invariant: `absRel_cMid` (the pre-CPI commit has the same Core
world), `absRel_of_accts_eq`, and `cpi7_finish`, which discharges the data-length lens of
`committed_cpi7_commit_eq` from the top-level Core handler facts. `AbstractInsLinkedCpiPool` composes them into
the exact `AbstractPoolStep` for all four pool CPIs.
-/
namespace Percolator.Verify.AbstractInsLinkedCpiRefine

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedVaultWire
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedCpiReplay Percolator.Verify.AbstractAuthenticLinkedCommitOther
open Percolator.Verify.AbstractAuthenticLinkedCommit Percolator.Verify.AbstractAuthenticLinkedMidInv
open Percolator.Verify.AbstractAuthenticLinkedCommitPrims Percolator.Verify.AbstractAuthenticLinkedCommitWriteback
open Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCorePoolBridge Percolator.Verify.AbstractCorePoolOps

/-- `AbsRel` only reads `accts` and `slot`. -/
theorem absRel_of_accts_eq {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    (hR : AbsRel progId c w) (hA : ∀ k, c'.accts k = c.accts k) (hS : c'.slot = c.slot) :
    AbsRel progId c' w where
  slotEq := hR.slotEq.trans (congrArg UInt64.toNat hS.symm)
  dexRel := fun k d => by
    rw [hA k]
    exact hR.dexRel k d
  mktRel := fun k m => by
    rw [hA k]
    exact hR.mktRel k m
  pflRel := fun k p => by
    rw [hA k]
    exact hR.pflRel k p
  splRel := fun k b => by
    rw [hA k]
    exact hR.splRel k b

private theorem rel_two {α : Type} {c c' : AccountDb} {k0 k1 : Pubkey} {Q : ChainAcct → α → Prop}
    {m : Pubkey → Option α} (hRel : ∀ k v, m k = some v ↔ ∃ a, c.accts k = some a ∧ Q a v)
    (hNo : ∀ k, (k = k0 ∨ k = k1) → (∀ a v, c.accts k = some a → ¬ Q a v) ∧ (∀ a v, c'.accts k = some a → ¬ Q a v))
    (hU : ∀ k, k ≠ k0 → k ≠ k1 → ∀ v, m k = some v ↔ ∃ a, c'.accts k = some a ∧ Q a v) :
    ∀ k v, m k = some v ↔ ∃ a, c'.accts k = some a ∧ Q a v := fun k v => by
  by_cases h : k = k0 ∨ k = k1
  · exact (hRel k v).trans ⟨fun ⟨a, ha, hQ⟩ => absurd hQ ((hNo k h).1 a v ha),
      fun ⟨a, ha, hQ⟩ => absurd hQ ((hNo k h).2 a v ha)⟩
  · exact hU k (fun e => h (Or.inl e)) (fun e => h (Or.inr e)) v

/-- The pre-CPI commit `cMid` writes only the two module-owned accounts, so it has the same Core world. -/
theorem absRel_cMid {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {cpiStart : SvmState} {w : AbstractWorld}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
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
    (hR : AbsRel coreId c w) (hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = modId)
    (hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = modId)
    (hNeCore : modId ≠ coreId) (hNeSpl : modId ≠ splTokenProgId) :
    AbsRel coreId (commitTx c metas sg cpiStart) w := by
  have hOwn : ∀ k, (k = (metas[0]'(by omega)).key ∨ k = (metas[1]'(by omega)).key) →
      (∀ a, c.accts k = some a → a.owner = modId) ∧
      (∀ a, (commitTx c metas sg cpiStart).accts k = some a → a.owner = modId) := by
    rintro k (rfl | rfl)
    · exact ⟨fun a ha => (acctOrEmpty_eq_of_lookup ha) ▸ hOwn0, fun a ha =>
        (cMid_slot_owner_preserved bounds hLen hNd hW0 hW1 hFr 0 (Or.inl rfl) a ha).trans hOwn0⟩
    · exact ⟨fun a ha => (acctOrEmpty_eq_of_lookup ha) ▸ hOwn1, fun a ha =>
        (cMid_slot_owner_preserved bounds hLen hNd hW0 hW1 hFr 1 (Or.inr rfl) a ha).trans hOwn1⟩
  have hO (k : Pubkey) (h0 : k ≠ (metas[0]'(by omega)).key) (h1 : k ≠ (metas[1]'(by omega)).key) :=
    cMid_accts_other bounds hLen hNd hFr h0 h1
  have hPres (k : Pubkey) (h0 : k ≠ (metas[0]'(by omega)).key) (h1 : k ≠ (metas[1]'(by omega)).key) :
      (∀ x, c.accts k = some x → ∃ x', (commitTx c metas sg cpiStart).accts k = some x' ∧
        x'.owner = x.owner ∧ x'.data = x.data) ∧
      (c.accts k = none → ∀ x', (commitTx c metas sg cpiStart).accts k = some x' → x'.data.size = 0) :=
    ⟨fun x hx => let ⟨x', hx', ho, hd, _⟩ := (hO k h0 h1).1 x hx
                 ⟨x', hx', ho, hd⟩, fun hN x' hx' => ((hO k h0 h1).2 hN x' hx').2⟩
  exact ⟨hR.slotEq,
    rel_two hR.dexRel (fun k hk => ⟨fun a _ ha hQ => hNeCore (((hOwn k hk).1 a ha).symm.trans hQ.1.1),
        fun a _ ha hQ => hNeCore (((hOwn k hk).2 a ha).symm.trans hQ.1.1)⟩)
      (fun k h0 h1 => dex_unchanged_at hR (hPres k h0 h1).1 (hPres k h0 h1).2),
    rel_two hR.mktRel (fun k hk => ⟨fun a _ ha hQ => hNeCore (((hOwn k hk).1 a ha).symm.trans hQ.1.1),
        fun a _ ha hQ => hNeCore (((hOwn k hk).2 a ha).symm.trans hQ.1.1)⟩)
      (fun k h0 h1 => mkt_unchanged_at hR (hPres k h0 h1).1 (hPres k h0 h1).2),
    rel_two hR.pflRel (fun k hk => ⟨fun a _ ha hQ => hNeCore (((hOwn k hk).1 a ha).symm.trans hQ.1.1),
        fun a _ ha hQ => hNeCore (((hOwn k hk).2 a ha).symm.trans hQ.1.1)⟩)
      (fun k h0 h1 => pfl_unchanged_at hR (hPres k h0 h1).1 (hPres k h0 h1).2),
    rel_two hR.splRel (fun k hk => ⟨fun a _ ha hQ => hNeSpl (((hOwn k hk).1 a ha).symm.trans hQ.1.1),
        fun a _ ha hQ => hNeSpl (((hOwn k hk).2 a ha).symm.trans hQ.1.1)⟩)
      (fun k h0 h1 => spl_unchanged_at hR (hPres k h0 h1).1 (hPres k h0 h1).2)⟩

/-- Data-length lens of one CPI-writable slot (local copy of the private `cpi7_slot_len_eq`). -/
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

/-- **Generic tail of the 7-account pool CPI replay**: from the top-level Core handler facts on the pre-CPI
    commit `cMid` (`PreGen` / `PostGen` and the SPL token program key), the data-length lens holds, so the
    committed chain after the CPI equals the top-level Core commit pointwise, and every key outside the DEX,
    market, token and vault accounts equals `cMid`. `hEq` is `committed_cpi7_commit_eq` with its lens open. -/
theorem cpi7_finish {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {cpiStart cpiEnd cs2' : SvmState} {j2 : Fin 10}
    {op : UInt8} {amtIx amt : UInt64} {src dst : Fin 7} {du : Dex → Dex} {mu : Market → Market}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hJ2 : j2.val ≠ 3 ∧ j2.val ≠ 4 ∧ j2.val ≠ 5 ∧ j2.val ≠ 6 ∧ j2.val ≠ 7 ∧ j2.val ≠ 8)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hSD : (src = 3 ∧ dst = 5) ∨ (src = 5 ∧ dst = 3))
    (b : TxSlotBundle (commitTx c metas sg cpiStart)
      [⟨(metas[3]'(by omega)).key, true⟩, ⟨(metas[4]'(by omega)).key, true⟩,
       ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[5]'(by omega)).key, true⟩,
       ⟨(metas[6]'(by omega)).key, false⟩, ⟨(metas[7]'(by omega)).key, true⟩,
       ⟨(metas[8]'(by omega)).key, false⟩]
      [(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key]
      (ByteArray.mk (#[op] ++ (u64ToLeBytes amtIx).toArray)) coreId 7)
    (hPre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (hPost : PostGen (svm_codec Market) b src dst 4 amt du mu defaultCpiHandler cs2')
    (hTok : b.key 6 = splTokenProgId)
    (hEq : Cpi7LensPreserved c metas sg hLen j2 cpiStart cs2' → ∀ key,
      (commitTx c metas sg cpiEnd).accts key = (commitTx (commitTx c metas sg cpiStart)
        [⟨(metas[3]'(by omega)).key, true⟩, ⟨(metas[4]'(by omega)).key, true⟩,
         ⟨(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key, false⟩, ⟨(metas[5]'(by omega)).key, true⟩,
         ⟨(metas[6]'(by omega)).key, false⟩, ⟨(metas[7]'(by omega)).key, true⟩,
         ⟨(metas[8]'(by omega)).key, false⟩]
        [(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt hLen)).key] cs2').accts key) :
    let cMid := commitTx c metas sg cpiStart
    let c' := commitTx c metas sg cpiEnd
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
    (∀ key, c'.accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key) ∧
    (∀ key, key ≠ k 3 → key ≠ k 4 → key ≠ k 5 → key ≠ k 7 → c'.accts key = cMid.accts key) := by
  intro cMid c' k cpiMetas
  have hNeK (i j : Fin 10) (hne : i.val ≠ j.val) : k i ≠ k j :=
    txAccSpecs_nonDup_key_ne c metas sg (Nat.lt_of_lt_of_le i.isLt hLen) (Nat.lt_of_lt_of_le j.isLt hLen)
      hne (hNd i) (hNd j)
  have hNodup : (cpiMetas.map TxAccMeta.key).Nodup := by
    simp only [cpiMetas, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hNeK 3 4 (by decide), hNeK 3 j2 (Ne.symm hJ2.1), hNeK 3 5 (by decide), hNeK 3 6 (by decide),
      hNeK 3 7 (by decide), hNeK 3 8 (by decide)⟩,
      ⟨hNeK 4 j2 (Ne.symm hJ2.2.1), hNeK 4 5 (by decide), hNeK 4 6 (by decide), hNeK 4 7 (by decide),
        hNeK 4 8 (by decide)⟩,
      ⟨hNeK j2 5 hJ2.2.2.1, hNeK j2 6 hJ2.2.2.2.1, hNeK j2 7 hJ2.2.2.2.2.1, hNeK j2 8 hJ2.2.2.2.2.2⟩,
      ⟨hNeK 5 6 (by decide), hNeK 5 7 (by decide), hNeK 5 8 (by decide)⟩,
      ⟨hNeK 6 7 (by decide), hNeK 6 8 (by decide)⟩, hNeK 7 8 (by decide), not_false⟩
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
      (∃ a3, (commitTx cMid cpiMetas [k j2] cs2').accts (k 5) = some a3 ∧ a3.data.size = 165) ∧
      (∃ a5, (commitTx cMid cpiMetas [k j2] cs2').accts (k 7) = some a5 ∧ a5.data.size = 165) := by
    rcases hSD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hSpl.srcSize, hSpl.dstSize, ⟨s', hs', hsSz'⟩, ⟨t', ht', htSz'⟩⟩
    · exact ⟨hSpl.dstSize, hSpl.srcSize, ⟨t', ht', htSz'⟩, ⟨s', hs', hsSz'⟩⟩
  obtain ⟨hSz5, hSz7, ⟨a3, ha3, ha3Sz⟩, ⟨a5, ha5, ha5Sz⟩⟩ := h57
  have hMW (m : TxAccMeta) (hm : m ∈ cpiMetas) (hw : m.isWritable = true) : metaIsWritable cpiMetas m.key = true :=
    List.any_eq_true.mpr ⟨m, hm, by simp [hw]⟩
  have hLens : Cpi7LensPreserved c metas sg hLen j2 cpiStart cs2' :=
    ⟨cpi7_slot_len_eq bounds hLen hNd hW0 hW1 hFr 3 0 (by decide : Dex.size.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k 3, true⟩ (by simp [cpiMetas]) rfl) (hCNd 0) hPre.dexSize hd' (hdSz'.trans hPre.dexSize),
     cpi7_slot_len_eq bounds hLen hNd hW0 hW1 hFr 4 1 (by decide : Market.size.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k 4, true⟩ (by simp [cpiMetas]) rfl) (hCNd 1) hPre.stSize hmPost (hmPostS.trans hPre.stSize),
     cpi7_slot_len_eq bounds hLen hNd hW0 hW1 hFr 5 3 (by decide : 165 ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k 5, true⟩ (by simp [cpiMetas]) rfl) (hCNd 3) hSz5 ha3 ha3Sz,
     cpi7_slot_len_eq bounds hLen hNd hW0 hW1 hFr 7 5 (by decide : 165 ≤ MAX_ACCOUNT_DATA_LEN.toNat)
        rfl (hMW ⟨k 7, true⟩ (by simp [cpiMetas]) rfl) (hCNd 5) hSz7 ha5 ha5Sz⟩
  refine ⟨hEq hLens, fun key h3 h4 h5 h7 => ?_⟩
  rw [hEq hLens key]
  have hRO : metaIsWritable cpiMetas key = false := by
    unfold metaIsWritable
    simp [cpiMetas, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h7]
  exact commitTx_readOnly_eq cMid cpiMetas [k j2] cs2' hRO

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsLinkedCpiRefine."
end Percolator.Verify.AbstractInsLinkedCpiRefine
