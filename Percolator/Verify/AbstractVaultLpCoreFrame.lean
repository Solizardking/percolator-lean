import Percolator.Verify.AbstractVaultLpNavMath
import Percolator.Verify.AbstractOpenOwnerBase

/-!
Core commit-frame helpers and Insurance/Reward/Deposit Core CPI deltas supporting BOTH classic SPL
Token AND Token-2022 (Issues #131, #150).

Proves directly from compiled Core handlers (zero assumed frame predicates, zero SPL-only guard) that:
1. `handleDepositCollateral` yields either owner/data stutter or exact `PositiveCollateralDelta`
   (even when `vaultAuthPda ∈ signers`), preserving every foreign-owned account (`vaultProgId`).
2. Every Core vault op (`PreGen`/`PostGen`) preserves `OpenPortfolioAt` on a portfolio it does not
   target and every foreign-owned account's `owner` and `data`. `AbstractVaultLpCoreCpi` instantiates
   this for the five Core CPIs invoked by `InsuranceModule` and `RewardModule`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpCoreFrame

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractVaultLpNavMath
open LeanSVM.Verify.ConstructiveChainAuto (acct_of_lookup)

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

/-- An open portfolio survives any commit that keeps its runtime owner and data size and
writes a header `hdr` with the same `magic`, `dex` and `owner` fields. -/
theorem OpenPortfolioAt.of_header_keep {p d o k : Pubkey} {c post : AccountDb}
    {before after : ChainAcct} {hdr : PortfolioHeader}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (hOwn : after.owner = before.owner)
    (hSz : after.data.size = before.data.size) (hHdr : pflOf after = hdr)
    (hKeep : hdr.magic = (pflOf before).magic ∧ hdr.dex = (pflOf before).dex ∧
      hdr.owner = (pflOf before).owner) :
    OpenPortfolioAt p d o post k := by
  subst hHdr
  obtain ⟨a, old, live, dex, owner⟩ := portfolio
  cases Option.some.inj (old.symm.trans lookup)
  exact ⟨after, committed, ⟨hOwn.trans live.1, hSz.trans live.2.1, hKeep.1.trans live.2.2⟩,
    hKeep.2.1.trans dex, hKeep.2.2.trans owner⟩

theorem OpenPortfolioAt.of_negativeCollateralDelta {p d o k : Pubkey} {c post : AccountDb}
    {before after : ChainAcct} {amount : UInt64}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (debit : NegativeCollateralDelta before after amount) :
    OpenPortfolioAt p d o post k ∧
    (pflOf after).matcherCtx = (pflOf before).matcherCtx ∧
    VaultRealizedEquity after = VaultRealizedEquity before - amount.toNat := by
  obtain ⟨_, hLe, hOwn, hSz, hHdr, hCap, _, _⟩ := debit
  refine ⟨OpenPortfolioAt.of_header_keep portfolio lookup committed hOwn hSz hHdr ⟨rfl, rfl, rfl⟩,
    by rw [hHdr], ?_⟩
  have hLock : (pflOf after).totalLockedMm = (pflOf before).totalLockedMm := by
    rw [hHdr]
  unfold VaultRealizedEquity
  rw [hCap, hLock]
  omega

theorem OpenPortfolioAt.of_matcherBindDelta {p d o k newCtx : Pubkey} {c post : AccountDb}
    {before after : ChainAcct}
    (portfolio : OpenPortfolioAt p d o c k) (lookup : c.accts k = some before)
    (committed : post.accts k = some after) (bind : MatcherBindDelta before after newCtx) :
    OpenPortfolioAt p d o post k ∧
    VaultRealizedEquity after = VaultRealizedEquity before := by
  obtain ⟨hOwn, hSz, hHdr, _⟩ := bind
  refine ⟨OpenPortfolioAt.of_header_keep portfolio lookup committed hOwn hSz hHdr ⟨rfl, rfl, rfl⟩, ?_⟩
  unfold VaultRealizedEquity
  rw [hHdr]

section VaultOpFrame

variable {α : Type} {codec : TypedStructCodec α} {c : AccountDb} {metas : List TxAccMeta}
  {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {post : SvmState}
  {b : TxSlotBundle c metas signers ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
  {du : Dex → Dex} {su : α → α} {stSz : UInt64} {stMagic : UInt32}
  (preG : PreGen codec b stSz stMagic)
  (pg : PostGen codec b src dst mint amount du su defaultCpiHandler post)
include pg

/-- Any account outside slots `{0, 1}` whose owner is neither SPL Token nor Token-2022 preserves
`owner` and `data` across any Core vault op (BOTH classic SPL Token AND Token-2022!). -/
private theorem core_vault_preserves_owner_data {key : Pubkey} {before : ChainAcct}
    (lookup : c.accts key = some before) (hNe0 : key ≠ b.key 0) (hNe1 : key ≠ b.key 1)
    (hNeSpl : before.owner ≠ splTokenProgId) (hNe22 : before.owner ≠ splToken2022ProgId) :
    ∃ after, (commitTx c metas signers post).accts key = some after ∧
      after.owner = before.owner ∧ after.data = before.data := by
  by_cases hs : key = b.key src
  · subst hs
    cases acct_of_lookup lookup
    exact pg.tokProg.elim (fun hTok1 => (hNeSpl (pg.spl hTok1).srcOwner).elim)
      (fun hTok22 => (pg.tok22Keep hTok22 src (Or.inl rfl) hNe22).1 _ lookup)
  · by_cases hd : key = b.key dst
    · subst hd
      cases acct_of_lookup lookup
      exact pg.tokProg.elim (fun hTok1 => (hNeSpl (pg.spl hTok1).dstOwner).elim)
        (fun hTok22 => (pg.tok22Keep hTok22 dst (Or.inr rfl) hNe22).1 _ lookup)
    · exact pg.others key before hNe0 hNe1 hs hd lookup

include preG

/-- Any Core vault op preserves `owner` and `data` of every account owned by a program other than
Core, SPL Token and Token-2022. -/
theorem core_vault_foreign_preserved
    (foreignProg fk : Pubkey) (fa : ChainAcct) (hNeCore : foreignProg ≠ pid)
    (hNeSpl : foreignProg ≠ splTokenProgId) (hNe22 : foreignProg ≠ splToken2022ProgId)
    (hFk : c.accts fk = some fa) (hOwn : fa.owner = foreignProg) :
    ∃ fa', (commitTx c metas signers post).accts fk = some fa' ∧
      fa'.owner = fa.owner ∧ fa'.data = fa.data := by
  refine core_vault_preserves_owner_data pg hFk ?_ ?_ (hOwn.symm ▸ hNeSpl) (hOwn.symm ▸ hNe22)
  · rintro rfl
    exact hNeCore (hOwn.symm.trans (acct_of_lookup hFk ▸ preG.dexOwner))
  · rintro rfl
    exact hNeCore (hOwn.symm.trans (acct_of_lookup hFk ▸ preG.stOwner))

/-- A Core vault op that does not target `pKey` as its state slot preserves the `owner` and `data`
of the open portfolio at `pKey`, hence `OpenPortfolioAt`. -/
theorem core_vault_miss_preserved {dexKey ownerKey pKey : Pubkey} {pre : ChainAcct}
    (hProgNeSpl : pid ≠ splTokenProgId) (hProgNe22 : pid ≠ splToken2022ProgId)
    (portfolio : OpenPortfolioAt pid dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNe1 : pKey ≠ b.key 1) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      after.owner = pre.owner ∧ after.data = pre.data ∧
      OpenPortfolioAt pid dexKey ownerKey (commitTx c metas signers post) pKey := by
  obtain ⟨a, old, live, _⟩ := id portfolio
  cases Option.some.inj (old.symm.trans lookup)
  obtain ⟨after, hClean, hOwnA, hDataA⟩ := core_vault_preserves_owner_data pg lookup (by
    rintro rfl
    exact (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat)
      ((preG.dexSize.symm.trans (congrArg (fun x => x.data.size) (acct_of_lookup lookup))).trans live.2.1))
    hNe1 (live.1.symm ▸ hProgNeSpl) (live.1.symm ▸ hProgNe22)
  exact ⟨after, hClean, hOwnA, hDataA, OpenPortfolioAt.of_header_keep portfolio lookup hClean hOwnA
    (congrArg ByteArray.size hDataA) (congrArg PortfolioHeader.readBytes hDataA) ⟨rfl, rfl, rfl⟩⟩

end VaultOpFrame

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
  by_cases hHit : pKey = b.key 1
  · subst hHit
    obtain ⟨after, hCom, hOwn, hSz, hHdr⟩ := res.1.stateCommit
    change pflOf after = { pflOf (b.acct 1) with
      capital := (pflOf (b.acct 1)).capital + byteArrayReadU64 ix 1 } at hHdr
    obtain ⟨after', hCom', hLegs⟩ := legs
    cases Option.some.inj (hCom.symm.trans hCom')
    cases acct_of_lookup lookup
    have hCred : PositiveCollateralDelta (b.acct 1) after (byteArrayReadU64 ix 1) :=
      ⟨UInt64.lt_iff_toNat_lt.mp hPos, hOwn, hSz, hHdr, hHdr ▸ MathAuto.toNat_add_eq hNoWrap,
        fun j => hLegs j j.isLt⟩
    exact ⟨after, hCom, Or.inr hCred,
      OpenPortfolioAt.of_positiveCollateralDelta portfolio lookup hCom hCred,
      core_vault_foreign_preserved preG res.1⟩
  · obtain ⟨after, hClean, hOwnA, hDataA, hOpen⟩ :=
      core_vault_miss_preserved preG res.1 hProgNeSpl w.hProgNe2022 portfolio lookup hHit
    exact ⟨after, hClean, Or.inl ⟨fun h => hHit (h b), hOwnA, hDataA⟩, hOpen,
      core_vault_foreign_preserved preG res.1⟩

#print axioms OpenPortfolioAt.of_header_keep
#print axioms OpenPortfolioAt.of_negativeCollateralDelta
#print axioms OpenPortfolioAt.of_matcherBindDelta
#print axioms core_vault_foreign_preserved
#print axioms core_vault_miss_preserved
#print axioms core_depositCollateral_signed_delta

end Percolator.Verify.AbstractVaultLpCoreFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpCoreFrame."
