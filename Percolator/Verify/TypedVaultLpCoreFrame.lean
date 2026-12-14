import Percolator.Verify.TypedVaultLpNavMath
import Percolator.Verify.TypedOpenOwnerScopedNi

/-!
Core commit-frame helpers and Insurance/Reward/Deposit Core CPI deltas supporting BOTH classic SPL
Token AND Token-2022 (Issues #131, #150).

Proves directly from compiled Core handlers (zero assumed frame predicates, zero SPL-only guard) that:
1. `handleDepositCollateral` yields either owner/data stutter or exact `PositiveCollateralDelta`
   (even when `vaultAuthPda ∈ signers`), preserving every foreign-owned account (`vaultProgId`).
2. All five Core CPIs invoked by `InsuranceModule` and `RewardModule` (`depositInsurance`,
   `withdrawInsurance`, `claimReward`, `depositBuffer`, `withdrawBuffer`) preserve both
   `OpenPortfolioAt` and every foreign-owned account's `owner` and `data`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpCoreFrame

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultSpecs Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedVaultLpNavMath

/-- Exact collateral-debit rule on an open portfolio (dual to `PositiveCollateralDelta`). -/
def NegativeCollateralDelta (before after : ChainAcct) (amount : UInt64) : Prop :=
  0 < amount.toNat ∧ amount.toNat ≤ (pflOf before).capital.toNat ∧
  after.owner = before.owner ∧ after.data.size = before.data.size ∧
  pflOf after = { pflOf before with capital := (pflOf before).capital - amount } ∧
  (pflOf after).capital.toNat = (pflOf before).capital.toNat - amount.toNat ∧
  (∀ j : Fin 8, legOf after j = legOf before j) ∧
  (pflOf after).totalIm.toNat ≤ (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat

/-- Exact one-shot matcher-context binding rule (only `matcherCtx` changes). -/
def MatcherBindDelta (before after : ChainAcct) (newCtx : Pubkey) : Prop :=
  after.owner = before.owner ∧ after.data.size = before.data.size ∧
  pflOf after = { pflOf before with matcherCtx := newCtx } ∧
  ∀ j : Fin 8, legOf after j = legOf before j

theorem OpenPortfolioAt.of_negativeCollateralDelta {p d o k : Pubkey} {c post : AccountDb}
    {before after : ChainAcct} {amount : UInt64}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (debit : NegativeCollateralDelta before after amount) :
    OpenPortfolioAt p d o post k ∧
    (pflOf after).matcherCtx = (pflOf before).matcherCtx ∧
    VaultRealizedEquity after = VaultRealizedEquity before - amount.toNat := by
  obtain ⟨a, old, live, dex, owner⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  obtain ⟨_, hLe, hOwn, hSz, hHdr, hCap, _, _⟩ := debit
  have hLock : (pflOf after).totalLockedMm = (pflOf before).totalLockedMm := by
    rw [hHdr]
  have hCtx : (pflOf after).matcherCtx = (pflOf before).matcherCtx := by
    rw [hHdr]
  refine ⟨⟨after, committed, ⟨hOwn.trans live.1, hSz.trans live.2.1,
    (congrArg PortfolioHeader.magic hHdr).trans live.2.2⟩,
    (congrArg PortfolioHeader.dex hHdr).trans dex,
    (congrArg PortfolioHeader.owner hHdr).trans owner⟩, hCtx, ?_⟩
  unfold VaultRealizedEquity
  rw [hCap, hLock]
  omega

theorem OpenPortfolioAt.of_matcherBindDelta {p d o k newCtx : Pubkey} {c post : AccountDb}
    {before after : ChainAcct}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (bind : MatcherBindDelta before after newCtx) :
    OpenPortfolioAt p d o post k ∧
    VaultRealizedEquity after = VaultRealizedEquity before := by
  obtain ⟨a, old, live, dex, owner⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  obtain ⟨hOwn, hSz, hHdr, _⟩ := bind
  refine ⟨⟨after, committed, ⟨hOwn.trans live.1, hSz.trans live.2.1,
    (congrArg PortfolioHeader.magic hHdr).trans live.2.2⟩,
    (congrArg PortfolioHeader.dex hHdr).trans dex,
    (congrArg PortfolioHeader.owner hHdr).trans owner⟩, ?_⟩
  unfold VaultRealizedEquity
  rw [hHdr]

/-- Any account outside slots `{0, 1}` whose owner is neither SPL Token nor Token-2022 preserves
`owner` and `data` across any Core vault op (BOTH classic SPL Token AND Token-2022!). -/
theorem core_vault_preserves_owner_data {α : Type} {codec : TypedStructCodec α}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid key : Pubkey} {before : ChainAcct} {post : SvmState}
    {b : TxSlotBundle c metas signers ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {su : α → α}
    (pg : PostGen codec b src dst mint amount du su defaultCpiHandler post)
    (lookup : c.accts key = some before) (hNe0 : key ≠ b.key 0) (hNe1 : key ≠ b.key 1)
    (hNeSpl : before.owner ≠ splTokenProgId) (hNe22 : before.owner ≠ splToken2022ProgId) :
    ∃ after, (commitTx c metas signers post).accts key = some after ∧
      after.owner = before.owner ∧ after.data = before.data := by
  by_cases hs : key = b.key src
  · rcases pg.tokProg with hTok1 | hTok22
    · have hRead : b.acct src = before := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, lookup]
      exact False.elim (hNeSpl (hRead ▸ (pg.spl hTok1).srcOwner))
    · have hRead : b.acct src = before := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, lookup]
      obtain ⟨a', h1, h2, h3⟩ := (pg.tok22Keep hTok22 src (Or.inl rfl) (hRead ▸ hNe22)).1 before (hs ▸ lookup)
      exact ⟨a', hs ▸ h1, h2, h3⟩
  · by_cases hd : key = b.key dst
    · rcases pg.tokProg with hTok1 | hTok22
      · have hRead : b.acct dst = before := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hd, lookup]
        exact False.elim (hNeSpl (hRead ▸ (pg.spl hTok1).dstOwner))
      · have hRead : b.acct dst = before := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hd, lookup]
        obtain ⟨a', h1, h2, h3⟩ := (pg.tok22Keep hTok22 dst (Or.inr rfl) (hRead ▸ hNe22)).1 before (hd ▸ lookup)
        exact ⟨a', hd ▸ h1, h2, h3⟩
    · exact pg.others key before hNe0 hNe1 hs hd lookup

/-- `handleDepositCollateral` (classic SPL OR Token-2022, for ANY `signers` including `vaultAuthPda`)
yields either owner/data stutter or exact `PositiveCollateralDelta`, preserving `OpenPortfolioAt`
and every foreign-owned account (`foreignProg ∉ {w.progId, splTokenProgId, splToken2022ProgId}`). -/
theorem core_depositCollateral_signed_delta {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    (hProgNeSpl : w.progId ≠ splTokenProgId)
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleDepositCollateral ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      (((¬ ∀ b : TxSlotBundle c metas signers ix w.progId 7, pKey = b.key 1) ∧
          after.owner = pre.owner ∧ after.data = pre.data) ∨
        PositiveCollateralDelta pre after (byteArrayReadU64 ix 1)) ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
      ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
        foreignProg ≠ w.progId → foreignProg ≠ splTokenProgId → foreignProg ≠ splToken2022ProgId →
        c.accts fk = some fa → fa.owner = foreignProg →
        ∃ fa', (commitTx c metas signers post).accts fk = some fa' ∧
          fa'.owner = fa.owner ∧ fa'.data = fa.data := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave w.progId
  obtain ⟨b, _, hPos, _, _, preG, res, legs, hNoWrap⟩ :=
    handleDepositCollateral_complete_noWrap bounds hPol w.hProgNe2022 run
  have hForeign : ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
      foreignProg ≠ w.progId → foreignProg ≠ splTokenProgId → foreignProg ≠ splToken2022ProgId →
      c.accts fk = some fa → fa.owner = foreignProg →
      ∃ fa', (commitTx c metas signers post).accts fk = some fa' ∧
        fa'.owner = fa.owner ∧ fa'.data = fa.data := by
    intro fp fk fa hNeCore hNeSpl hNe22 hFk hOwn
    refine core_vault_preserves_owner_data res.1 hFk ?_ ?_ (hOwn.symm ▸ hNeSpl) (hOwn.symm ▸ hNe22)
    · intro hEq
      have hRead : b.acct 0 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
      exact hNeCore (hOwn.symm.trans (hRead ▸ preG.dexOwner))
    · intro hEq
      have hRead : b.acct 1 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
      exact hNeCore (hOwn.symm.trans (hRead ▸ preG.stOwner))
  by_cases hHit : pKey = b.key 1
  · obtain ⟨after, hCom, hOwn, hSz, hHdr⟩ := res.1.stateCommit
    change pflOf after = { pflOf (b.acct 1) with
      capital := (pflOf (b.acct 1)).capital + byteArrayReadU64 ix 1 } at hHdr
    obtain ⟨after', hCom', hLegs⟩ := legs
    have hSame : after = after' := Option.some.inj (hCom.symm.trans hCom')
    have hPreEq : b.acct 1 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hHit, lookup]
    rw [← hHit] at hCom
    rw [hPreEq] at hOwn hSz hHdr hNoWrap
    have hCred : PositiveCollateralDelta pre after (byteArrayReadU64 ix 1) := by
      refine ⟨UInt64.lt_iff_toNat_lt.mp hPos, hOwn, hSz, hHdr, ?_, fun j => ?_⟩
      · rw [hHdr]
        exact MathAuto.toNat_add_eq hNoWrap
      · rw [hSame, ← hPreEq]
        exact hLegs j j.isLt
    exact ⟨after, hCom, Or.inr hCred,
      OpenPortfolioAt.of_positiveCollateralDelta portfolio lookup hCom hCred, hForeign⟩
  · obtain ⟨a, old, live, hDex, hOwnP⟩ := portfolio
    cases Option.some.inj (old.symm.trans lookup)
    obtain ⟨after, hClean, hOwnA, hDataA⟩ := core_vault_preserves_owner_data res.1 lookup (by
      intro hEq
      have hRead : b.acct 0 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
      exact (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat)
        ((preG.dexSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1))
      hHit (live.1.symm ▸ hProgNeSpl) (live.1.symm ▸ w.hProgNe2022)
    have hPflEq : pflOf after = pflOf pre := by simp only [pflOf, hDataA]
    exact ⟨after, hClean, Or.inl ⟨fun h => hHit (h b), hOwnA, hDataA⟩,
      ⟨after, hClean, ⟨hOwnA.trans live.1, hDataA ▸ live.2.1, hPflEq ▸ live.2.2⟩,
        hPflEq ▸ hDex, hPflEq ▸ hOwnP⟩, hForeign⟩

/-- Helper for market-level Core ops (`deposit/withdraw Insurance/Buffer`, `claimReward`) supporting
BOTH classic SPL Token AND Token-2022: preserves any `OpenPortfolioAt` AND every `foreignProg`-owned
account's `owner` and `data`. -/
theorem core_market_vault_op_preserves {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {mu : Market → Market}
    (hProgNeSpl : w.progId ≠ splTokenProgId)
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre)
    (preG : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (pg : PostGen (svm_codec Market) b src dst mint amount du mu defaultCpiHandler post) :
    (∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      after.owner = pre.owner ∧ after.data = pre.data) ∧
    OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
    ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
      foreignProg ≠ w.progId → foreignProg ≠ splTokenProgId → foreignProg ≠ splToken2022ProgId →
      c.accts fk = some fa → fa.owner = foreignProg →
      ∃ fa', (commitTx c metas signers post).accts fk = some fa' ∧
        fa'.owner = fa.owner ∧ fa'.data = fa.data := by
  obtain ⟨a, old, live, hDex, hOwnP⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  obtain ⟨after, hPfl, hOwnA, hDataA⟩ := core_vault_preserves_owner_data pg lookup (by
    intro hEq
    have hRead : b.acct 0 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
    exact (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat)
      ((preG.dexSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1))
    (by
    intro hEq
    have hRead : b.acct 1 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, lookup]
    exact (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat)
      ((preG.stSize.symm.trans (congrArg (fun x => x.data.size) hRead)).trans live.2.1))
    (live.1.symm ▸ hProgNeSpl) (live.1.symm ▸ w.hProgNe2022)
  have hPflEq : pflOf after = pflOf pre := by simp only [pflOf, hDataA]
  refine ⟨⟨after, hPfl, hOwnA, hDataA⟩,
    ⟨after, hPfl, ⟨hOwnA.trans live.1, hDataA ▸ live.2.1, hPflEq ▸ live.2.2⟩,
      hPflEq ▸ hDex, hPflEq ▸ hOwnP⟩, ?_⟩
  intro fp fk fa hNeCore hNeSpl hNe22 hFk hOwn
  refine core_vault_preserves_owner_data pg hFk ?_ ?_ (hOwn.symm ▸ hNeSpl) (hOwn.symm ▸ hNe22)
  · intro hEq
    have hRead : b.acct 0 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
    exact hNeCore (hOwn.symm.trans (hRead ▸ preG.dexOwner))
  · intro hEq
    have hRead : b.acct 1 = fa := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEq, hFk]
    exact hNeCore (hOwn.symm.trans (hRead ▸ preG.stOwner))

#print axioms OpenPortfolioAt.of_negativeCollateralDelta
#print axioms OpenPortfolioAt.of_matcherBindDelta
#print axioms core_vault_preserves_owner_data
#print axioms core_depositCollateral_signed_delta
#print axioms core_market_vault_op_preserves

end Percolator.Verify.TypedVaultLpCoreFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpCoreFrame."
