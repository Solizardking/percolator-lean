/-
  Percolator.Verify.AbstractOpenOwnerBase — Core open-portfolio predicates,
  lamport/collateral delta rules, readonly/external transport, and flat recovery.
-/
import Percolator.Verify.TypedCoreOwnerScopedNi
import Percolator.Verify.AbstractCoreExactRules
import Percolator.Verify.AbstractVaultSpecsCollateral
import LeanSVM.Verify.OwnerNiAuto
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractVaultSpecs

/-- Exact collateral-credit rule, including all header fields and all eight leg records.
The natural-number equation rules out wrapping credits. No owner-signature premise occurs. -/
def PositiveCollateralDelta (before after : ChainAcct) (amount : UInt64) : Prop :=
  0 < amount.toNat ∧ after.owner = before.owner ∧ after.data.size = before.data.size ∧
  pflOf after = {pflOf before with capital := (pflOf before).capital + amount} ∧
  (pflOf after).capital.toNat = (pflOf before).capital.toNat + amount.toNat ∧
  ∀ j : Fin 8, legOf after j = legOf before j

/-- Rent-reclaim credits preserve every portfolio data byte and cannot debit lamports. -/
def LamportCreditOnly (before after : ChainAcct) : Prop :=
  after.data = before.data ∧ after.owner = before.owner ∧ before.lamports ≤ after.lamports

/-- The stronger flatness predicate excludes active pending claims as well as positions. -/
def allLegsInactive (account : ChainAcct) : Prop :=
  ∀ j : Fin 8, (legOf account j).active = 0

/-- A live portfolio with its DEX and authority fixed, allowing arbitrary legs and delegation. -/
def OpenPortfolioAt (progId dexKey ownerKey : Pubkey) (db : AccountDb) (pflKey : Pubkey) : Prop :=
  ∃ a, db.accts pflKey = some a ∧ IsPflAcct progId a ∧
    (pflOf a).dex = dexKey ∧ (pflOf a).owner = ownerKey

/-- Account lookup equality transports open portfolios without a flatness assumption. -/
theorem OpenPortfolioAt.of_lookup_eq
    {p d o k : Pubkey} {c post : AccountDb} (portfolio : OpenPortfolioAt p d o c k)
    (same : post.accts k = c.accts k) : OpenPortfolioAt p d o post k := by
  obtain ⟨a, lookup, fields⟩ := portfolio
  exact ⟨a, same.trans lookup, fields⟩

/-- Runtime ownership and every portfolio byte survive a lamport-only credit. -/
theorem OpenPortfolioAt.of_lamportCreditOnly
    {p d o k : Pubkey} {c post : AccountDb} {before after : ChainAcct}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (credit : LamportCreditOnly before after) :
    OpenPortfolioAt p d o post k := by
  obtain ⟨a, old, fields⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  refine ⟨after, committed, ?_⟩
  simpa only [IsPflAcct, pflOf, credit.1, credit.2.1] using fields

/-- The unsigned positive collateral rule transports the open portfolio's exact identity. -/
theorem OpenPortfolioAt.of_positiveCollateralDelta
    {p d o k : Pubkey} {c post : AccountDb} {before after : ChainAcct} {amount : UInt64}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (credit : PositiveCollateralDelta before after amount) :
    OpenPortfolioAt p d o post k := by
  obtain ⟨_, old, live, dex, owner⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  obtain ⟨_, runtimeOwner, size, header, _, _⟩ := credit
  exact ⟨after, committed, ⟨runtimeOwner.trans live.1, size.trans live.2.1,
    (congrArg PortfolioHeader.magic header).trans live.2.2⟩,
    (congrArg PortfolioHeader.dex header).trans dex,
    (congrArg PortfolioHeader.owner header).trans owner⟩

/-- A tick stutters on the complete portfolio account, including its lamports. -/
theorem openPortfolio_tick_delta
    {c post : AccountDb} {key : Pubkey} {before : ChainAcct}
    (accounts : post.accts = c.accts) (lookup : c.accts key = some before) :
    ∃ after, post.accts key = some after ∧ after = before :=
  ⟨before, accounts ▸ lookup, rfl⟩

/-- Foreign programs can credit an open portfolio's lamports, preserving the complete data array.
The exact account equation also preserves the key and executable flag. -/
theorem openPortfolio_externalTx_delta
    {w : TypedWorld} {c post : AccountDb} {ext key : Pubkey} {before : ChainAcct}
    (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c post)
    (lookup : c.accts key = some before) (owned : before.owner = w.progId) :
    ∃ after, post.accts key = some after ∧ LamportCreditOnly before after ∧
      after = {before with lamports := after.lamports} :=
  let ⟨after, hPost, hCred, hEq⟩ := OwnerNiAuto.externalTx_lamportCreditOnly ne step lookup owned
  ⟨after, hPost, ⟨hCred.1, hCred.2.1, hCred.2.2.2.2⟩, hEq⟩

/-- Every foreign-program transaction preserves an open portfolio and its exact authority. -/
theorem OpenPortfolioAt.of_external
    {w : TypedWorld} {c post : AccountDb} {ext owner key : Pubkey}
    (portfolio : OpenPortfolioAt w.progId w.dexKey owner c key) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c post) :
    OpenPortfolioAt w.progId w.dexKey owner post key := by
  obtain ⟨before, lookup, live, dex, authority⟩ := portfolio
  obtain ⟨after, committed, credit, _⟩ := openPortfolio_externalTx_delta ne step lookup live.1
  exact OpenPortfolioAt.of_lamportCreditOnly ⟨before, lookup, live, dex, authority⟩ lookup committed credit

/-- Byte preservation fixes both the stored authority and every leg record. -/
theorem lamportCreditOnly_preserves_portfolio
    {before after : ChainAcct} (credit : LamportCreditOnly before after) :
    after.owner = before.owner ∧ (pflOf after).owner = (pflOf before).owner ∧
    ∀ j : Fin 8, legOf after j = legOf before j :=
  ⟨credit.2.1, congrArg (fun bytes => (PortfolioHeader.readBytes bytes).owner) credit.1,
    fun j => congrArg (fun bytes => portfolioLayout.readSlotBytes bytes j) credit.1⟩

/-- The three account effects allowed by the requested stronger flat recovery statement.
This relation is separate from a classification of arbitrary compiled Core transactions. -/
inductive FlatRecoveryRuleDelta : ChainAcct → ChainAcct → Prop where
  | stutter {before after : ChainAcct} (same : after = before) : FlatRecoveryRuleDelta before after
  | lamportCreditOnly {before after : ChainAcct} (credit : LamportCreditOnly before after) :
      FlatRecoveryRuleDelta before after
  | unsignedDeposit {before after : ChainAcct} (amount : UInt64)
      (credit : PositiveCollateralDelta before after amount) : FlatRecoveryRuleDelta before after

/-- All three recovery effects preserve both owners and every leg, without a flatness assumption. -/
theorem flatRecoveryRuleDelta_preserves_owner_and_legs
    {before after : ChainAcct} (delta : FlatRecoveryRuleDelta before after) :
    after.owner = before.owner ∧ (pflOf after).owner = (pflOf before).owner ∧
    ∀ j : Fin 8, legOf after j = legOf before j := by
  cases delta with
  | stutter same => exact same ▸ ⟨rfl, rfl, fun _ => rfl⟩
  | lamportCreditOnly credit => exact lamportCreditOnly_preserves_portfolio credit
  | unsignedDeposit _ credit =>
    exact ⟨credit.2.1, by simpa only using congrArg PortfolioHeader.owner credit.2.2.2.1, credit.2.2.2.2.2⟩

/-- Inactive leg slots remain byte-for-byte identical under the recovery relation. -/
theorem flatRecoveryRuleDelta_preserves_inactive
    {before after : ChainAcct} (delta : FlatRecoveryRuleDelta before after)
    (inactive : allLegsInactive before) : allLegsInactive after := by
  intro j
  rw [(flatRecoveryRuleDelta_preserves_owner_and_legs delta).2.2 j]
  exact inactive j

/-- Successful compiled deposits obey the exact positive credit rule even for open portfolios.
The returned bundle identifies the actual depositing portfolio, rather than an assumed target. -/
theorem depositCollateral_exact_delta
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid cpi)
    (ne2022 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid cpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas sg ix pid 7, ∃ after : ChainAcct,
      (commitTx c metas sg post).accts (b.key 1) = some after ∧
      PositiveCollateralDelta (b.acct 1) after (byteArrayReadU64 ix 1) := by
  obtain ⟨b, _, positive, _, _, _, result, ⟨after', committed', sameLegs⟩, noWrap⟩ :=
    handleDepositCollateral_complete_noWrap bounds policy ne2022 run
  obtain ⟨after, committed, owner, size, header⟩ := result.1.stateCommit
  change pflOf after = {pflOf (b.acct 1) with capital := (pflOf (b.acct 1)).capital + byteArrayReadU64 ix 1} at header
  have same : after = after' := Option.some.inj (committed.symm.trans committed')
  refine ⟨b, after, committed, UInt64.lt_iff_toNat_lt.mp positive, owner, size, header, ?_, ?_⟩
  · rw [header]
    exact MathAuto.toNat_add_eq noWrap
  · intro j
    rw [same]
    exact sameLegs j j.isLt

/-- In particular an unsigned deposit can strictly increase capital while losing no legs. -/
theorem positiveCollateralDelta_strict {before after : ChainAcct} {amount : UInt64}
    (delta : PositiveCollateralDelta before after amount) :
    (pflOf before).capital.toNat < (pflOf after).capital.toNat ∧
    (pflOf after).owner = (pflOf before).owner ∧
    (∀ j : Fin 8, legOf after j = legOf before j) :=
  let ⟨positive, _, _, header, capital, legs⟩ := delta
  ⟨by omega, by simpa only using congrArg PortfolioHeader.owner header, legs⟩

/-- Read-only/nonmatching transaction metas give exact account stutter, independently of leg count. -/
theorem readonly_portfolio_stutter
    {c : AccountDb} {pid key : Pubkey} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler}
    (readonly : ∀ m ∈ metas, m.isWritable = true → m.key ≠ key) :
    (executeChainTxnWithCpi c pid Core.dispatch metas sg ix cpi).accts key = c.accts key :=
  OwnerNiAuto.executeChainTxnWithCpi_readOnly_eq c pid Core.dispatch metas sg ix cpi readonly

/-- The Core read-only route transports an open portfolio even when its owner signs elsewhere. -/
theorem openPortfolio_readonly_delta
    {c : AccountDb} {pid key : Pubkey} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {before : ChainAcct}
    (readonly : ∀ m ∈ metas, m.isWritable = true → m.key ≠ key)
    (lookup : c.accts key = some before) :
    ∃ after, (executeChainTxnWithCpi c pid Core.dispatch metas sg ix cpi).accts key = some after ∧
      after = before :=
  ⟨before, (readonly_portfolio_stutter readonly).trans lookup, rfl⟩

/-- Flat recovery retains nondelegation and the existing slot-flat predicate.
It permits positive collateral credits and clearing of already-flat pending claims. -/
theorem flat_owner_scoped_history_recovery
    {w : TypedWorld} {c0 cN : AccountDb} {owner key : Pubkey} {floor : Nat}
    (history : OwnerScopedHistory w owner key c0 cN)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey owner c0 key floor) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey owner cN key floor :=
  flat_nondelegated_survives_owner_scoped_history history flat

theorem openPfl_ne_of_size {p d o k : Pubkey} {c : AccountDb} {a : ChainAcct}
    (hOpen : OpenPortfolioAt p d o c k) {k' : Pubkey} (hk' : c.accts k' = some a)
    (hNe : a.data.size ≠ portfolioLayout.totalSize.toNat) : k ≠ k' :=
  let ⟨_, lk, live, _⟩ := hOpen
  OwnerNiAuto.key_ne_of_data_size_ne lk hk' (live.2.1.symm ▸ hNe.symm)

theorem open_full_span_sub_slot {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {j : Fin n} (nd : b.nonDup j = true) {x : Ptr}
    (inside : inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x) :
    inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x := by
  have offset := u64_add_ofNat_toNat_noWrap (a := b.slotPtr j.val) (k := 40)
    (Nat.lt_trans (by omega) (b.slot_info nd).2.1)
  change (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 at offset
  unfold inSpanNat at inside ⊢
  rw [offset] at inside
  omega

theorem open_commit_stutter {c metas signers ix pid n key} {post : SvmState}
    (b : TxSlotBundle c metas signers ix pid n) {dirty : List (Fin n)}
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtySlots (dirty.map Fin.val) x → post.mem x = b.sPre.mem x)
    (clean : ∀ i ∈ dirty, key ≠ b.key i) {before : ChainAcct} (lookup : c.accts key = some before) :
    (commitTx c metas signers post).accts key = some before := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix pid post key before b.hB lookup
  intro j hj same nd _ x hx
  have info := serializeTx_slot_info c metas signers ix pid b.hB hj nd
  have orig : c.acctOrEmpty (metas[j]'hj).key = before := AgaveAuto.acctOrEmpty_eq_of_lookup (same ▸ lookup)
  have bound := orig ▸ info.2.1
  have inside : inSlotFull (b.slotPtr j) before.data.size x := by
    have off : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 := u64_add_toNat_noWrap (by
      change (b.slotPtr j).toNat + 88 + before.data.size + _ < 2 ^ 64 at bound
      change (b.slotPtr j).toNat + 40 < 2 ^ 64
      omega)
    change inSpanNat (b.slotPtr j + 40) (48 + before.data.size) x at hx
    unfold inSpanNat at hx
    unfold inSlotFull inSpanNat
    rw [off] at hx
    omega
  apply frame x (Nat.le_trans info.1 inside.1)
  rintro ⟨i, member, ndi, hit⟩
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp member
  have sameIdx : k = i := Fin.ext eq
  subst k
  have ne : i.val ≠ j := fun h => clean i hk (Eq.symm (by
    change (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key = key
    simpa only [h] using same))
  exact inSlotFull_disjoint_of_ne c metas signers ix pid b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) hj ne
    (b.hNonDup i ndi) nd (orig ▸ inside) hit

theorem open_commit_preserved_slot {c metas signers ix pid n post before}
    (b : TxSlotBundle c metas signers ix pid n) (j : Fin n)
    (nd : ((txAccSpecs c metas signers)[j.val]'(txAccSpecs_length .. ▸
      Nat.lt_of_lt_of_le j.isLt b.hLen)).isDup = false)
    (lookup : c.accts (b.key j) = some before)
    (keep : ∀ x, inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x →
      post.mem x = b.sPre.mem x) : (commitTx c metas signers post).accts (b.key j) = some before := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix pid post (b.key j) before b.hB lookup
  intro k hk key ndk _ x hx
  have idx : j.val = k := txAccSpecs_nonDup_unique c metas signers
    (Nat.lt_of_lt_of_le j.isLt b.hLen) hk nd ndk key.symm
  subst k
  have original : b.acct j = before := AgaveAuto.acctOrEmpty_eq_of_lookup lookup
  apply keep x
  change inSpanNat (b.slotPtr j.val + 40) (48 + before.data.size) x at hx
  simpa only [original] using hx

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerBase."
end Percolator.Verify.AbstractOpenOwnerBase
