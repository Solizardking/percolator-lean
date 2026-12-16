import Percolator.Verify.AbstractRewardAccountLiveness
/-! Two-tier write masks, `Frame` lifting from `commitTx`, effect predicates `D1`-`D4`, and epoch/receipt helpers. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbWorld
open LeanSVM Input Verify MathSpecs Percolator RewardModule AbstractRewardAccountDb AbstractRewardAccountReadback
open AbstractRewardAccountTrace AbstractRewardAccountComplete AbstractRewardAccountOpStart AbstractRewardAccountOpBid
open AbstractRewardAccountOpSettle AbstractRewardAccountOpClaim AbstractRewardAccountVerifiedTrace
open AbstractRewardAccountLiveness AbstractRewardTraceInv TypedRewardCompiledTrace AbstractRewardFullTrace
abbrev V (t : RewardDbTxn) (c : AccountDb) (j : Nat) : AccountView :=
  accPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) j
abbrev AtKey (t : RewardDbTxn) (j : Nat) (k : Pubkey) : Prop := (t.metas[j]?).map TxAccMeta.key = some k
abbrev Nd (c : AccountDb) (t : RewardDbTxn) (j : Nat) (hj : j < t.metas.length) : Prop :=
  ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup = false
abbrev SerOk (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn) (z : SvmState) : Prop :=
  ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z.mem x = (t.serialize L c).mem x
abbrev Run (a : Pubkey) (L : RewardDbLayout) (c d : AccountDb) (t : RewardDbTxn) (op : UInt8) : Prop :=
  CompleteRewardDbInv a L c ∧ a ∉ t.signers ∧ byteArrayRead t.ix 0 = op ∧ t.Bound L c ∧ t.Succeeds L c d
abbrev Mask := Pubkey → Nat → Prop
def Slot (t : RewardDbTxn) (c : AccountDb) (k : Pubkey) (p : AccountView) : Prop :=
  ∃ (j : Nat) (h : j < t.metas.length), (t.metas[j]'h).key = k ∧ Nd c t j h ∧ p = V t c j
def Local (t : RewardDbTxn) (c : AccountDb) (u : SvmState) (W : Mask) : Prop :=
  ∀ k p, Slot t c k p → metaIsWritable t.metas k = true → accOwner u p = dbOwner c k ∧
    (u.readU64 (p + 80)).toNat = (dbData c k).size ∧
    ∀ i, i < (dbData c k).size → ¬ W k i → u.mem (p.dataPtr + UInt64.ofNat i) = byteArrayRead (dbData c k) i
structure Frame (c d : AccountDb) (W : Mask) : Prop where
  owner : ∀ k, dbOwner d k = dbOwner c k
  size : ∀ k, (dbData d k).size = (dbData c k).size
  byte : ∀ k i, ¬ W k i → byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i
theorem liftFrame {t : RewardDbTxn} {c : AccountDb} {u : SvmState} {W : Mask}
    (h : Local t c u W) : Frame c (commitTx c t.metas t.signers u) W := by
  let d := commitTx c t.metas t.signers u
  have one (k : Pubkey) : dbOwner d k = dbOwner c k ∧ (dbData d k).size = (dbData c k).size ∧
      ∀ i, ¬ W k i → byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i := by
    cases w : metaIsWritable t.metas k with
    | false =>
      simp only [d, dbOwner, dbData, Chain.acctOrEmpty, commitTx_readOnly_eq _ _ _ _ w]
      exact ⟨trivial, trivial, fun _ _ => trivial⟩
    | true =>
      obtain ⟨j, hj, hk, nd, eq⟩ := commitTx_writable_slot c t.metas t.signers u w
      obtain ⟨o, n, b⟩ := h k (V t c j) ⟨j, hj, hk, nd, rfl⟩ w
      have data : dbData d k = readByteArray u (V t c j).dataPtr (dbData c k).size := by
        rw [← n]
        unfold dbData d Chain.acctOrEmpty
        rw [eq]
        rfl
      have own : dbOwner d k = dbOwner c k := by
        unfold dbOwner d Chain.acctOrEmpty
        rw [eq]
        exact o
      refine ⟨own, data ▸ readByteArray_size .., fun i hi => by
        rw [data]
        exact if fit : i < (dbData c k).size then (byteArrayRead_readByteArray _ _ _ _ fit).trans (b i fit hi)
          else by simp [byteArrayRead, readByteArray_size, fit]⟩
  exact ⟨fun k => (one k).1, fun k => (one k).2.1, fun k => (one k).2.2⟩
theorem Frame.same {c d : AccountDb} {W : Mask} {k : Pubkey} (h : Frame c d W) (off : ∀ i, ¬ W k i) :
    dbData d k = dbData c k := byteArray_ext_of_read_eq (h.size k) fun i _ => h.byte k i (off i)
theorem frozenWord {c d : AccountDb} {W : Mask} {k : Pubkey} {o : UInt64}
    (fr : Frame c d W) (f : ∀ i, i < 8 → ¬ W k (o.toNat + i)) : dbWord d k o = dbWord c k o :=
  byteArrayReadU64_eq_of_bytes (fun i hi => fr.byte _ _ (f i hi))
theorem recUniq {L : RewardDbLayout} {c : AccountDb} {k e x : Pubkey} {id j : UInt64}
    (h : RewardReceiptBound L c k e id) : RewardReceiptBound L c k x j ↔ x = e ∧ j = id :=
  let ⟨own, mg, cfg, ep, i⟩ := h
  by simp [RewardReceiptBound, own, mg, cfg, ep, i, eq_comm]
abbrev N (c : AccountDb) (k : Pubkey) (i : UInt64) : Nat := (dbWord c k i).toNat
abbrev bal (c : AccountDb) (k : Pubkey) : Nat := N c k SPL_TOKEN_AMOUNT_OFF
abbrev magic (c : AccountDb) (k : Pubkey) : UInt32 := (dbWord c k 0).toUInt32
abbrev E (c : AccountDb) (e : Pubkey) : Epoch := dbEpoch c e []
abbrev amt (c : AccountDb) (r : Pubkey) : Nat := N c r BidOff.amount
abbrev A (L : RewardDbLayout) (c : AccountDb) : Nat := N c L.cfgKey RewOff.activeQuote
abbrev R (L : RewardDbLayout) (c : AccountDb) : Nat := N c L.cfgKey RewOff.rolloverQuote
abbrev P (L : RewardDbLayout) (c : AccountDb) : Nat := N c L.cfgKey RewOff.pendingClaims
def dust (x : Epoch) (b : Nat) : Nat :=
  if 0 < x.totalBids ∧ x.claimedBids + b = x.totalBids then x.remaining - x.payout b else 0
def edits (L : RewardDbLayout) (c : AccountDb) (op : UInt8) (e r : Pubkey) : Mask := fun k i =>
  (dbOwner c k ≠ L.progId ∧ k ≠ L.quoteVaultKey ∧ k ≠ L.targetEscrowKey) ∨
  ((op = 3 ∨ op = 4) ∧ k = L.quoteVaultKey ∧ 64 ≤ i ∧ i < 72) ∨
  (op ≠ 1 ∧ k = L.targetEscrowKey ∧ 64 ≤ i ∧ i < 72) ∨
  (k = L.cfgKey ∧ ((op = 1 ∧ 296 ≤ i ∧ i < 376) ∨ (op = 3 ∧ 344 ≤ i) ∨ (op = 4 ∧ 368 ≤ i ∧ i < 384))) ∨
  (k = e ∧ (op = 1 ∨ (op = 2 ∧ 64 ≤ i ∧ i < 72) ∨ (op = 3 ∧ (i = 4 ∨ 72 ≤ i ∧ i < 80)) ∨ (op = 4 ∧ 96 ≤ i))) ∨
  (k = r ∧ (op = 2 ∨ op = 4))
def D1 (L : RewardDbLayout) (c d : AccountDb) (e : Pubkey) : Prop :=
  dbOwner c e = L.progId ∧ magic c e = 0 ∧ magic d e = MAGIC_EPOCH ∧ dbPubkey d e EpochOff.cfg = L.cfgKey ∧
  dbByte d e EpochOff.settled = 0 ∧ dbPubkey d L.cfgKey RewOff.activeEpochAcc = e ∧ (E d e).quotePot = A L d ∧
  (E d e).totalBids = 0 ∧ (E d e).claimedBids = 0 ∧ (E d e).claimedQuote = 0 ∧ A L d + R L d = R L c
def D2 (L : RewardDbLayout) (c d : AccountDb) (e r : Pubkey) : Prop :=
  (magic c r = 0 ∨ RewardReceiptBound L c r e (dbWord c e EpochOff.epochId)) ∧
  RewardReceiptBound L d r e (dbWord c e EpochOff.epochId) ∧ ∃ n : Nat, 0 < n ∧
  bal d L.targetEscrowKey = bal c L.targetEscrowKey + n ∧
  (E d e).totalBids = (E c e).totalBids + n ∧ amt d r = (if magic c r = 0 then 0 else amt c r) + n
def D3 (L : RewardDbLayout) (c d : AccountDb) (e : Pubkey) : Prop :=
  let x := E c e
  let y := epochQuotePaidNat x.quotePot x.totalBids x.virtBids
  dbByte d e EpochOff.settled = 1 ∧ (E d e).quotePaid = y ∧ A L d = 0 ∧
  R L d = R L c + (x.quotePot - y) ∧ P L d = P L c + y ∧ bal c L.quoteVaultKey ≤ bal d L.quoteVaultKey
def D4 (L : RewardDbLayout) (c d : AccountDb) (e r : Pubkey) : Prop :=
  let x := E c e
  let b := amt c r
  let y := x.payout b
  magic d r = MAGIC_CLOSED ∧ (E d e).claimedBids = x.claimedBids + b ∧
  (E d e).claimedQuote = x.claimedQuote + y + dust x b ∧ P L d + y + dust x b = P L c ∧
  R L d = R L c + dust x b ∧ bal d L.quoteVaultKey + y = bal c L.quoteVaultKey ∧
  bal c L.targetEscrowKey ≤ bal d L.targetEscrowKey
abbrev Rows := List (Pubkey × List Pubkey)
def cut (L : RewardDbLayout) (e : Pubkey) (b f : Rows) (p q : List Pubkey) : RewardDbLayout :=
  { L with settledEpochs := b ++ (e, p ++ q) :: f }
abbrev Split (L : RewardDbLayout) (e r : Pubkey) (b f : Rows) (p q : List Pubkey) : Prop :=
  L.settledEpochs = b ++ (e, p ++ r :: q) :: f
theorem srcNeQuote {a k bidder : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    (h : CompleteRewardDbInv a L c) (us : a ∉ t.signers) (sig : bidder ∈ t.signers)
    (auth : dbPubkey c k 32 = bidder ∨ byteArrayReadU32 (dbData c k) 72 = 1) : k ≠ L.quoteVaultKey := by
  rintro rfl
  exact auth.elim (fun eq => h.quote_authority_not_signer us (eq.symm ▸ sig)) fun eq => by
    rw [h.custody.quoteDelegate] at eq
    contradiction
theorem mintNeQuote {a k : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    (h : CompleteRewardDbInv a L c) (sz : (dbData c k).size = 82) : k ≠ L.quoteVaultKey :=
  fun heq => absurd (heq ▸ h.custody.quoteInitialized) (by simp [dbByte, byteArrayRead, sz])
theorem mintNeTarget {a k : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    (h : CompleteRewardDbInv a L c) (sz : (dbData c k).size = 82) : k ≠ L.targetEscrowKey :=
  fun heq => absurd (heq ▸ h.custody.targetInitialized) (by simp [dbByte, byteArrayRead, sz])
theorem charge {x : Epoch} (h : x.Inv) (l r : List Nat) (b : Nat) (s : x.unclaimed = l ++ b :: r) :
    (x.close b (l ++ r)).remaining + x.payout b + dust x b = x.remaining ∧
    (x.close b (l ++ r)).claimedQuote = x.claimedQuote + x.payout b + dust x b :=
  have _ := h.claim_bounds (show b ∈ x.unclaimed by simp [s])
  by unfold dust Epoch.remaining Epoch.close
     dsimp
     unfold Epoch.remaining at *
     split
     all_goals omega
theorem bidSum {c d : AccountDb} {r : Pubkey} {xs : List Pubkey} (nd : xs.Nodup) (n : Nat)
    (frame : ∀ k ∈ xs, k ≠ r → amt d k = amt c k) (v : amt d r = (if r ∈ xs then amt c r else 0) + n) :
    ((if r ∈ xs then xs else r :: xs).map (amt d)).sum = (xs.map (amt c)).sum + n := by
  by_cases hr : r ∈ xs
  · obtain ⟨l, h, rfl⟩ := List.append_of_mem hr
    rw [ite_eq_left hr] at v ⊢
    simp only [List.nodup_append, List.nodup_cons] at nd
    have ne : r ∉ l ++ h := fun hm =>
      (List.mem_append.mp hm).elim (fun hl => nd.2.2 r hl r (List.mem_cons_self ..) rfl) nd.2.1.1
    have sum := congrArg List.sum (List.map_congr_left fun k hk => frame k ((List.mem_append.mp hk).elim
        (fun h1 => List.mem_append_left _ h1) (fun h2 => List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
      (fun heq => ne (heq ▸ hk)) : ((l ++ h).map (amt d)) = ((l ++ h).map (amt c)))
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at sum ⊢
    omega
  · rw [ite_eq_right hr] at v ⊢
    rw [List.map_cons, List.sum_cons, List.map_congr_left fun k hk => frame k hk (fun heq => hr (heq ▸ hk)),
      v, Nat.zero_add, Nat.add_comm]
theorem zeroPay {x : Epoch} (h : x.Inv) (b : Nat) (mem : b ∈ x.unclaimed)
    (z : ¬ (0 < b ∧ 0 < x.totalBids)) : x.payout b = 0 :=
  have bound := (h.claim_bounds mem).1
  by simp [Epoch.payout, batchPayoutNat, show b = 0 by omega]
theorem settleRow {x : Epoch} (b : x.claimedBids = 0) (q : x.claimedQuote = 0) (sum : x.unclaimed.sum = x.totalBids) :
    ({ x with quotePaid := epochQuotePaidNat x.quotePot x.totalBids x.virtBids } : Epoch).Inv :=
  by cases x
     dsimp at *
     subst_vars
     exact epoch_settle_inv _ _ _
theorem ne_of_magic_ne {c : AccountDb} {k x : Pubkey} {m1 m2 : UInt32} (hk : magic c k = m1) (hx : magic c x = m2)
    (hne : m1 ≠ m2) : k ≠ x := fun h => hne ((h ▸ hk).symm.trans hx)
theorem ne24_1 : ¬ ((1 : UInt8) = 2 ∨ (1 : UInt8) = 4) := by decide
theorem ne24_3 : ¬ ((3 : UInt8) = 2 ∨ (3 : UInt8) = 4) := by decide
theorem dbPubkey_congr {c d : AccountDb} {k : Pubkey} {o : UInt64}
    (h0 : dbWord d k o = dbWord c k o) (h1 : dbWord d k (o + 8) = dbWord c k (o + 8))
    (h2 : dbWord d k (o + 16) = dbWord c k (o + 16)) (h3 : dbWord d k (o + 24) = dbWord c k (o + 24)) :
    dbPubkey d k o = dbPubkey c k o := by
  unfold dbPubkey
  rw [h0, h1, h2, h3]
theorem magic_of_word {c d : AccountDb} {k : Pubkey} {m : UInt32}
    (hw : dbWord d k 0 = dbWord c k 0) (hc : magic c k = m) : magic d k = m := (hw ▸ hc : (dbWord d k 0).toUInt32 = m)
theorem edits_byte_at {op : UInt8} {e r k : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {i : Nat}
    (fr : Frame c d (edits L c op e r)) (hk : dbOwner c k = L.progId ∨ k = L.quoteVaultKey ∨ k = L.targetEscrowKey)
    (hq : k = L.quoteVaultKey → ¬ ((op = 3 ∨ op = 4) ∧ 64 ≤ i ∧ i < 72))
    (ht : k = L.targetEscrowKey → ¬ (op ≠ 1 ∧ 64 ≤ i ∧ i < 72))
    (hc : k = L.cfgKey → ¬ ((op = 1 ∧ 296 ≤ i ∧ i < 376) ∨ (op = 3 ∧ 344 ≤ i) ∨ (op = 4 ∧ 368 ≤ i ∧ i < 384)))
    (he : k = e → ¬ (op = 1 ∨ (op = 2 ∧ 64 ≤ i ∧ i < 72) ∨ (op = 3 ∧ (i = 4 ∨ 72 ≤ i ∧ i < 80)) ∨ (op = 4 ∧ 96 ≤ i)))
    (hr : k = r → ¬ (op = 2 ∨ op = 4)) : byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i :=
  fr.byte k i fun hw => hw.elim (fun ⟨h1, h2, h3⟩ => hk.elim h1 (Or.elim · h2 h3))
    (Or.elim · (fun ⟨h1, h2, h3⟩ => hq h2 ⟨h1, h3⟩) (Or.elim · (fun ⟨h1, h2, h3⟩ => ht h2 ⟨h1, h3⟩)
      (Or.elim · (fun ⟨h1, h2⟩ => hc h1 h2) (Or.elim · (fun ⟨h1, h2⟩ => he h1 h2) (fun ⟨h1, h2⟩ => hr h1 h2)))))
theorem edits_other_same {op : UInt8} {ap e r k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv ap L c) (fr : Frame c d (edits L c op e r)) (own : dbOwner c k = L.progId)
    (hc : k ≠ L.cfgKey) (he : k ≠ e) (hr : op = 2 ∨ op = 4 → k ≠ r) : dbData d k = dbData c k :=
  have hv := inv.accounting.binding.not_vault own
  fr.same fun _ hw => hw.elim (fun ⟨h1, _⟩ => h1 own)
    (Or.elim · (fun ⟨_, h1, _⟩ => hv.1 h1) (Or.elim · (fun ⟨_, h1, _⟩ => hv.2 h1)
      (Or.elim · (fun ⟨h1, _⟩ => hc h1) (Or.elim · (fun ⟨h1, _⟩ => he h1) (fun ⟨h1, h2⟩ => hr h2 h1)))))
end Percolator.Verify.AbstractRewardDbWorld
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbWorld."
