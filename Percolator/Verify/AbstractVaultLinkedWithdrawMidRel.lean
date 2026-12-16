import Percolator.Verify.AbstractVaultLinkedWithdrawMid
import LeanSVM.Verify.Hygiene

/-!
`AbsRel` at the pre-CPI commit of a `PercolatorVault` Op 3 run with lamport writes (Issue #176).

`mid_keep_acct`: under `MidKeep`, every key other than the vault (slot 0) and the receipt (slot 1) keeps its
owner and data in `commitTx c metas sg q`. The owner account at slot 2 is included: only its lamport word may
differ. `mid_owner`: the vault and the receipt keep their owner program. `absRel_mid`: `AbsRel` of the entry
chain transports to the commit when that owner program is neither Core nor SPL Token.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawMidRel

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractVaultLinkedWithdrawMid

variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {modId coreId : Pubkey}
  {hCpi : VerifyCpiHandler} {q : SvmState}

/-- A byte of the owner word, the length word or the data of a slot whose key is neither the vault nor the
    receipt is outside `WdDirty`. -/
private theorem clean_hdr (bounds : AgaveTxBounds c metas sg ix) (hLen : 3 ≤ metas.length)
    (hNd : ∀ k (hk : k < 3), ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false)
    {j : Nat} (hj : j < metas.length) (hj0 : j ≠ 0) (hj1 : j ≠ 1)
    (hNdJ : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false) {x : Ptr}
    (hx : ((accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 72) ∨
      ((accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 80 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
          (c.acctOrEmpty (metas[j]'hj).key).data.size)) :
    ¬ WdDirty (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) (c.acctOrEmpty (metaKeyOrZero metas 0)).data.size
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) (c.acctOrEmpty (metaKeyOrZero metas 1)).data.size
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) x := by
  have g0 := geo bounds (by omega : 0 < metas.length) (hNd 0 (by decide))
  have g1 := geo bounds (by omega : 1 < metas.length) (hNd 1 (by decide))
  have gj := geo bounds hj hNdJ
  have a0 := apart bounds (by omega : 0 < metas.length) hj (Ne.symm hj0)
  have a1 := apart bounds (by omega : 1 < metas.length) hj (Ne.symm hj1)
  rw [keyOr (by omega : 0 < metas.length), keyOr (by omega : 1 < metas.length)]
  unfold WdDirty
  by_cases hj2 : j = 2
  · subst hj2
    omega
  · have g2 := geo bounds (by omega : 2 < metas.length) (hNd 2 (by decide))
    have a2 := apart bounds (by omega : 2 < metas.length) hj (Ne.symm hj2)
    omega

/-- **Other keys keep owner and data at the pre-CPI commit.** -/
theorem mid_keep_acct (bounds : AgaveTxBounds c metas sg ix) (hLen : 3 ≤ metas.length)
    (hNd : ∀ k (hk : k < 3), ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false)
    (hKeep : MidKeep c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) q)
    {key : Pubkey} (hk0 : key ≠ metaKeyOrZero metas 0) (hk1 : key ≠ metaKeyOrZero metas 1) :
    (∀ a, c.accts key = some a → ∃ a', (commitTx c metas sg q).accts key = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data) ∧
    (c.accts key = none → ∀ a', (commitTx c metas sg q).accts key = some a' → a'.data.size = 0) := by
  rw [keyOr (by omega : 0 < metas.length)] at hk0
  rw [keyOr (by omega : 1 < metas.length)] at hk1
  have h40 (p : Ptr) (hp : p.toNat + 88 < 2 ^ 64) : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by
    change p.toNat + 40 < 2 ^ 64
    omega)
  have h80 (p : Ptr) (hp : p.toNat + 88 < 2 ^ 64) : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by
    change p.toNat + 80 < 2 ^ 64
    omega)
  have hDp (p : Ptr) (hp : p.toNat + 88 < 2 ^ 64) : (AccountView.dataPtr p).toNat = p.toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by
      change p.toNat + 88 < 2 ^ 64
      omega)]
    rfl
  refine ⟨fun a ha => ?_, fun hNone a' ha' => ?_⟩
  · obtain ⟨a', h1, h2, h3, -⟩ := commitTx_preserves_acct_outside_written_slots c metas sg ix modId hCpi q _ key a
      bounds ha (fun x hx hW => hKeep x hx hW) (fun j hj hNdJ hkj x hx => by
        have gj := geo bounds hj hNdJ
        have hA : c.acctOrEmpty (metas[j]'hj).key = a := by
          unfold Chain.acctOrEmpty
          rw [hkj, ha]
        rw [hA] at gj
        refine clean_hdr bounds hLen hNd hj (fun h => hk0 (by
          subst h
          exact hkj.symm)) (fun h => hk1 (by
          subst h
          exact hkj.symm)) hNdJ ?_
        rw [hA]
        unfold inSlotHeaderOrData inSpanNat at hx
        rw [h40 _ (by omega), h80 _ (by omega), hDp _ (by omega)] at hx
        omega)
    exact ⟨a', h1, h2, h3⟩
  · by_cases hWrt : metaIsWritable metas key = true
    · obtain ⟨j, hj, hKj, hNdJ, hCom⟩ := commitTx_writable_slot c metas sg q hWrt
      rw [hCom] at ha'
      cases ha'
      have hI := serializeTx_slot_info c metas sg ix modId bounds hj hNdJ
      have gj := geo bounds hj hNdJ
      have hE : c.acctOrEmpty (metas[j]'hj).key = c.acctOrEmpty key := by rw [hKj]
      have hSz0 : (c.acctOrEmpty key).data.size = 0 := by
        simp [Chain.acctOrEmpty, hNone]
      have hR := readU64_eq_of_memEqRange (s1 := q) (s2 := serializeTx c metas sg ix modId)
        (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset) (by
          have := h80 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (by omega)
          change (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + 80).toNat + 8 ≤ 2 ^ 64
          omega) fun x hx => by
        unfold inSpan at hx
        have e := h80 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (by omega)
        change (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + 80).toNat ≤ x.toNat ∧
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + 80).toNat + 8 at hx
        exact hKeep x (by omega) (clean_hdr bounds hLen hNd hj (fun h => hk0 (by
          subst h
          exact hKj.symm)) (fun h => hk1 (by
          subst h
          exact hKj.symm)) hNdJ (Or.inr (by omega)))
      rw [readChainAcctFromSlot_size, hR, hI.2.2.2.2.2.2.1, hE, hSz0]
      rfl
    · rw [commitTx_readOnly_eq c metas sg q (Bool.eq_false_iff.mpr hWrt), hNone] at ha'
      cases ha'

/-- **The vault and the receipt keep their owner program at the pre-CPI commit.** -/
theorem mid_owner (bounds : AgaveTxBounds c metas sg ix) (hLen : 3 ≤ metas.length)
    (hNd : ∀ k (hk : k < 3), ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false)
    (hKeep : MidKeep c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) q)
    {j : Nat} (hj2 : j < 2) (hW : metaIsWritable metas (metas[j]'(by omega)).key = true) (a : ChainAcct)
    (ha : (commitTx c metas sg q).accts (metas[j]'(by omega)).key = some a) :
    a.owner = (c.acctOrEmpty (metas[j]'(by omega)).key).owner := by
  have hj : j < metas.length := by omega
  have hNdJ := hNd j (by omega)
  rw [commitTx_writable_at_slot c metas sg q hW hj rfl hNdJ] at ha
  cases ha
  have hI := serializeTx_slot_info c metas sg ix modId bounds hj hNdJ
  have g0 := geo bounds (by omega : 0 < metas.length) (hNd 0 (by decide))
  have g1 := geo bounds (by omega : 1 < metas.length) (hNd 1 (by decide))
  have g2 := geo bounds (by omega : 2 < metas.length) (hNd 2 (by decide))
  have a01 := apart bounds (by omega : 0 < metas.length) (by omega : 1 < metas.length) (by decide)
  have a02 := apart bounds (by omega : 0 < metas.length) (by omega : 2 < metas.length) (by decide)
  have a12 := apart bounds (by omega : 1 < metas.length) (by omega : 2 < metas.length) (by decide)
  have gj := geo bounds hj hNdJ
  have hOwnPtr : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 40 := by
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by
      change _ + 40 < 2 ^ 64
      omega)]
    rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [readChainAcctFromSlot_owner, readPubkey_eq_of_memEqRange (s1 := q) (s2 := serializeTx c metas sg ix modId)
    (a := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) (by omega) fun x hx => by
      unfold inSpan at hx
      rw [hOwnPtr, h32] at hx
      refine hKeep x (by omega) ?_
      rw [keyOr (by omega : 0 < metas.length), keyOr (by omega : 1 < metas.length)]
      unfold WdDirty
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · omega
      · omega]
  exact hI.2.2.2.2.1

private theorem rel_two {α : Type} {c c' : AccountDb} {k0 k1 : Pubkey} {Q : ChainAcct → α → Prop}
    {m : Pubkey → Option α} (hRel : ∀ k v, m k = some v ↔ ∃ a, c.accts k = some a ∧ Q a v)
    (hNo : ∀ k, (k = k0 ∨ k = k1) → (∀ a v, c.accts k = some a → ¬ Q a v) ∧ (∀ a v, c'.accts k = some a → ¬ Q a v))
    (hU : ∀ k, k ≠ k0 → k ≠ k1 → ∀ v, m k = some v ↔ ∃ a, c'.accts k = some a ∧ Q a v) :
    ∀ k v, m k = some v ↔ ∃ a, c'.accts k = some a ∧ Q a v := fun k v => by
  by_cases h : k = k0 ∨ k = k1
  · exact (hRel k v).trans ⟨fun ⟨a, ha, hQ⟩ => absurd hQ ((hNo k h).1 a v ha),
      fun ⟨a, ha, hQ⟩ => absurd hQ ((hNo k h).2 a v ha)⟩
  · exact hU k (fun e => h (Or.inl e)) (fun e => h (Or.inr e)) v

/-- `AbsRel` is insensitive to two accounts owned by a program other than Core and SPL Token on both sides,
    when every other account keeps its owner and data (or is created empty). -/
theorem absRel_except_two {c c' : AccountDb} {w : AbstractWorld} {k0 k1 : Pubkey}
    (hR : AbsRel coreId c w) (hSlot : c'.slot = c.slot) (hNeCore : modId ≠ coreId)
    (hNeSpl : modId ≠ splTokenProgId)
    (hOwn : ∀ k, (k = k0 ∨ k = k1) →
      (∀ a, c.accts k = some a → a.owner = modId) ∧ (∀ a, c'.accts k = some a → a.owner = modId))
    (hPres : ∀ k, k ≠ k0 → k ≠ k1 →
      (∀ x, c.accts k = some x → ∃ x', c'.accts k = some x' ∧ x'.owner = x.owner ∧ x'.data = x.data) ∧
      (c.accts k = none → ∀ x', c'.accts k = some x' → x'.data.size = 0)) :
    AbsRel coreId c' w :=
  ⟨hR.slotEq.trans (congrArg UInt64.toNat hSlot.symm),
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

/-- **`AbsRel` at the pre-CPI commit**, with lamport writes on the receipt and the owner allowed. -/
theorem absRel_mid {w : AbstractWorld} (bounds : AgaveTxBounds c metas sg ix) (hLen : 3 ≤ metas.length)
    (hNd : ∀ k (hk : k < 3), ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false)
    (hKeep : MidKeep c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) q)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hR : AbsRel coreId c w) (hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = modId)
    (hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = modId)
    (hNeCore : modId ≠ coreId) (hNeSpl : modId ≠ splTokenProgId) :
    AbsRel coreId (commitTx c metas sg q) w := by
  refine absRel_except_two (k0 := metaKeyOrZero metas 0) (k1 := metaKeyOrZero metas 1) hR rfl hNeCore hNeSpl
    (fun k hk => ?_) (fun k h0 h1 => mid_keep_acct bounds hLen hNd hKeep h0 h1)
  rw [keyOr (by omega : 0 < metas.length), keyOr (by omega : 1 < metas.length)] at hk
  rcases hk with rfl | rfl
  · exact ⟨fun a ha => (acctOrEmpty_eq_of_lookup ha) ▸ hOwn0, fun a ha =>
      (mid_owner bounds hLen hNd hKeep (j := 0) (by decide) hW0 a ha).trans hOwn0⟩
  · exact ⟨fun a ha => (acctOrEmpty_eq_of_lookup ha) ▸ hOwn1, fun a ha =>
      (mid_owner bounds hLen hNd hKeep (j := 1) (by decide) hW1 a ha).trans hOwn1⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawMidRel."
end Percolator.Verify.AbstractVaultLinkedWithdrawMidRel
