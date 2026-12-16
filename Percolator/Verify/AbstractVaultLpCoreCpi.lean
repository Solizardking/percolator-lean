import Percolator.Verify.AbstractVaultLpCoreFrame
import Percolator.Verify.AbstractToken2022VaultBase
/-! Compiled Core CPI deltas for `PercolatorVault`, `InsuranceModule`, and `RewardModule` (SPL & Token-2022). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultLpCoreCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs Percolator
open Percolator.Core.SimpleOps Percolator.Core.VaultOps Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.AbstractOpenOwnerBase
open LeanSVM.Verify.ConstructiveChainAuto (acct_of_lookup acctOrEmpty_of_lookup)
open Percolator.Verify.AbstractVaultLpNavMath Percolator.Verify.AbstractVaultLpCoreFrame

/-- `handleWithdrawCollateral` (classic SPL OR Token-2022, INCLUDING `ownerKey ∈ signers` with
`pKey` writable!) produces either owner/data stutter or exact `NegativeCollateralDelta`, preserving
`OpenPortfolioAt` and every `foreignProg`-owned account (`foreignProg ∉ {Core, SPL, Token-2022}`). -/
theorem core_withdrawCollateral_signed_delta {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    (hProgNeSpl : w.progId ≠ splTokenProgId)
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      (((¬ ∀ b : TxSlotBundle c metas signers ix w.progId 7, pKey = b.key 1) ∧
          after.owner = pre.owner ∧ after.data = pre.data) ∨
        NegativeCollateralDelta pre after (byteArrayReadU64 ix 1)) ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
      ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
        foreignProg ≠ w.progId → foreignProg ≠ splTokenProgId → foreignProg ≠ splToken2022ProgId →
        c.accts fk = some fa → fa.owner = foreignProg →
        ∃ fa', (commitTx c metas signers post).accts fk = some fa' ∧
          fa'.owner = fa.owner ∧ fa'.data = fa.data := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave w.progId
  obtain ⟨b, _, hPos, hLe, _, _, preG, res, legs, _, _, hIm, _⟩ :=
    handleWithdrawCollateral_complete bounds hPol w.hProgNe2022 run
  by_cases hHit : pKey = b.key 1
  · subst hHit
    obtain ⟨after, hCom, hOwn, hSz, hHdr⟩ := res.1.stateCommit
    change pflOf after = { pflOf (b.acct 1) with
      capital := (pflOf (b.acct 1)).capital - byteArrayReadU64 ix 1 } at hHdr
    obtain ⟨after', hCom', hLegs⟩ := legs
    cases Option.some.inj (hCom.symm.trans hCom')
    cases acct_of_lookup lookup
    have hHdrP : PortfolioHeader.read b.sPre (b.dataPtr 1) = pflOf (b.acct 1) := preG.stRead.symm
    rw [hHdrP] at hLe hIm
    have hCapSub : (pflOf after).capital.toNat =
        (pflOf (b.acct 1)).capital.toNat - (byteArrayReadU64 ix 1).toNat :=
      hHdr ▸ UInt64.toNat_sub_of_le _ _ hLe
    have hDeb : NegativeCollateralDelta (b.acct 1) after (byteArrayReadU64 ix 1) :=
      ⟨UInt64.lt_iff_toNat_lt.mp hPos, UInt64.le_iff_toNat_le.mp hLe, hOwn, hSz, hHdr, hCapSub,
        fun j => hLegs j j.isLt, hCapSub ▸ hHdr ▸ hIm⟩
    exact ⟨after, hCom, Or.inr hDeb, (OpenPortfolioAt.of_negativeCollateralDelta portfolio lookup
      hCom hDeb).1, core_vault_foreign_preserved preG res.1⟩
  · obtain ⟨after, hClean, hOwnA, hDataA, hOpen⟩ :=
      core_vault_miss_preserved preG res.1 hProgNeSpl w.hProgNe2022 portfolio lookup hHit
    exact ⟨after, hClean, Or.inl ⟨fun h => hHit (h b), hOwnA, hDataA⟩, hOpen,
      core_vault_foreign_preserved preG res.1⟩

/-- Compiled `handleSetPortfolioMatcher` (INCLUDING `ownerKey ∈ signers`!) produces either stutter
or exact `MatcherBindDelta`, preserving `OpenPortfolioAt` and every foreign-owned account. -/
theorem core_setPortfolioMatcher_signed_delta {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      (after = pre ∨
        MatcherBindDelta pre after ((metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero)) ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
      ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
        foreignProg ≠ w.progId → c.accts fk = some fa → fa.owner = foreignProg →
        (commitTx c metas signers post).accts fk = some fa := by
  obtain ⟨⟨b, old, hOld, _, _, afterPfl, hCom, hOwn, hSz, hHdr, hLegs, hOthers⟩, hFresh⟩ :=
    setPortfolioMatcher_effect bounds run
  have hForeign : ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
      foreignProg ≠ w.progId → c.accts fk = some fa → fa.owner = foreignProg →
      (commitTx c metas signers post).accts fk = some fa := by
    intro fp fk fa hNe hFk hFaOwn
    refine (hOthers fk ?_ (fun hNone => by simp [hFk] at hNone)).trans hFk
    rintro rfl
    obtain ⟨old', hOld', hOwnP, _⟩ := hFresh b
    cases Option.some.inj (hFk.symm.trans hOld')
    exact hNe (hFaOwn.symm.trans hOwnP)
  by_cases hHit : pKey = b.pflKey
  · subst hHit
    cases Option.some.inj (hOld.symm.trans lookup)
    obtain ⟨a, oldP, live, _, _⟩ := id portfolio
    cases Option.some.inj (oldP.symm.trans lookup)
    have hBind : MatcherBindDelta pre afterPfl ((metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero) := by
      refine ⟨hOwn.trans live.1.symm, hSz.trans live.2.1.symm, hHdr, fun j => ?_⟩
      have hList := congrArg (fun xs => xs[j.val]?) hLegs
      have hLt : j.val < portfolioLayout.count.toNat := j.isLt
      simp only [TypedStructArray.slotListBytes, List.getElem?_ofFn, hLt, ↓reduceDIte,
        Option.some.injEq] at hList
      exact hList
    exact ⟨afterPfl, hCom, Or.inr hBind, OpenPortfolioAt.of_header_keep portfolio lookup hCom
      hBind.1 hBind.2.1 hHdr ⟨rfl, rfl, rfl⟩, hForeign⟩
  · have hKeep := (hOthers pKey hHit (fun hNone => by simp [lookup] at hNone)).trans lookup
    exact ⟨pre, hKeep, Or.inl rfl, portfolio.of_lookup_eq (hKeep.trans lookup.symm), hForeign⟩

/-- Compiled `handleInitPortfolio` never modifies an already-live `OpenPortfolioAt` (since
`MAGIC_PORTFOLIO ≠ 0`) and preserves every initialized account (`magic ≠ 0`). -/
theorem core_initPortfolio_signed_stutter {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    (commitTx c metas signers post).accts pKey = some pre ∧
    OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
    ∀ (fk : Pubkey) (fa : ChainAcct),
      c.accts fk = some fa → byteArrayReadU32 fa.data 0 ≠ 0 →
      (commitTx c metas signers post).accts fk = some fa := by
  obtain ⟨⟨b, _, _, hOthers⟩, hFresh⟩ := initPortfolio_effect bounds run
  obtain ⟨a, old, live, _, _⟩ := id portfolio
  cases Option.some.inj (old.symm.trans lookup)
  have hNe : ∀ (fk : Pubkey) (fa : ChainAcct), c.accts fk = some fa →
      byteArrayReadU32 fa.data 0 ≠ 0 → (commitTx c metas signers post).accts fk = some fa := by
    intro fk fa hFk hMag
    refine (hOthers fk ?_ (fun hNone => by simp [hFk] at hNone)).trans hFk
    rintro rfl
    obtain ⟨oldP, hOldP, _, hZ, _⟩ := hFresh b
    cases Option.some.inj (hFk.symm.trans hOldP)
    exact hMag hZ
  have hKeep := hNe pKey pre lookup fun hZ =>
    (by decide : MAGIC_PORTFOLIO ≠ 0) (live.2.2.symm.trans hZ)
  exact ⟨hKeep, portfolio.of_lookup_eq (hKeep.trans lookup.symm), hNe⟩

/-- All five Core ops invoked by `InsuranceModule` and `RewardModule` (`depositInsurance`,
`withdrawInsurance`, `claimReward`, `depositBuffer`, `withdrawBuffer`) preserve BOTH
`OpenPortfolioAt` AND every foreign-owned account's `owner` and `data` across BOTH classic SPL
Token AND Token-2022! -/
theorem core_ins_rew_cpi_stutter {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState} {op : LiveOp}
    (hProgNeSpl : w.progId ≠ splTokenProgId)
    (hOp : op ∈ [.depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (run : op.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    (∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      after.owner = pre.owner ∧ after.data = pre.data) ∧
    OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
    ∀ (foreignProg fk : Pubkey) (fa : ChainAcct),
      foreignProg ≠ w.progId → foreignProg ≠ splTokenProgId → foreignProg ≠ splToken2022ProgId →
      c.accts fk = some fa → fa.owner = foreignProg →
      ∃ fa', (commitTx c metas signers post).accts fk = some fa' ∧
        fa'.owner = fa.owner ∧ fa'.data = fa.data := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave w.progId
  obtain ⟨b, src, dst, mint, amount, du, mu, preG, pg⟩ :
      ∃ (b : TxSlotBundle c metas signers ix w.progId 7) (src dst mint : Fin 7) (amount : UInt64)
        (du : Dex → Dex) (mu : Market → Market), PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧
        PostGen (svm_codec Market) b src dst mint amount du mu defaultCpiHandler post := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hOp
    rcases hOp with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨b, _, _, _, _, _, preG, res, _⟩ :=
        handleDepositInsurance_gen_noWrap bounds hPol w.hProgNe2022 run
      exact ⟨b, _, _, _, _, _, _, preG, res⟩
    · obtain ⟨b, _, _, _, _, _, _, _, _, preG, res⟩ :=
        handleWithdrawInsurance_gen bounds hPol w.hProgNe2022 run
      exact ⟨b, _, _, _, _, _, _, preG, res⟩
    · obtain ⟨b, _, _, _, _, _, _, _, _, preG, res, _⟩ :=
        handleClaimReward_complete bounds hPol w.hProgNe2022 run
      exact ⟨b, _, _, _, _, _, _, preG, res⟩
    · obtain ⟨b, _, _, _, _, _, preG, res⟩ :=
        handleDepositBuffer_gen bounds hPol w.hProgNe2022 run
      exact ⟨b, _, _, _, _, _, _, preG, res⟩
    · obtain ⟨b, _, _, _, _, _, _, _, _, preG, res⟩ :=
        handleWithdrawBuffer_gen bounds hPol w.hProgNe2022 run
      exact ⟨b, _, _, _, _, _, _, preG, res⟩
  obtain ⟨a, old, live, _⟩ := id portfolio
  cases Option.some.inj (old.symm.trans lookup)
  obtain ⟨after, hPfl, hOwnA, hDataA, hOpen⟩ :=
    core_vault_miss_preserved preG pg hProgNeSpl w.hProgNe2022 portfolio lookup (by
      rintro rfl
      exact (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat)
        ((preG.stSize.symm.trans (congrArg (fun x => x.data.size) (acct_of_lookup lookup))).trans live.2.1))
  exact ⟨⟨after, hPfl, hOwnA, hDataA⟩, hOpen, core_vault_foreign_preserved preG pg⟩

/-- Readback equality between `post`'s slot-1 `PortfolioHeader` and committed `after` after Core
Op 7 (`handleWithdrawCollateral`), supporting BOTH classic SPL Token and Token-2022. -/
theorem withdrawCollateral_post_read_eq {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pKey : Pubkey} {post : SvmState} {after : ChainAcct}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post)
    (hHit : ∀ b : TxSlotBundle c metas signers ix w.progId 7, pKey = b.key 1)
    (hAfter : (commitTx c metas signers post).accts pKey = some after) :
    ∃ b : TxSlotBundle c metas signers ix w.progId 7,
      PortfolioHeader.read post (b.dataPtr 1) = pflOf after := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave w.progId
  obtain ⟨b, _, _, _, _, _, preG, res, _, _, _, _, _⟩ :=
    handleWithdrawCollateral_complete bounds hPol w.hProgNe2022 run
  have hRun' := run
  unfold handleWithdrawCollateral at hRun'
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, hTail⟩ := (bind_ok_iff ..).mp hRun'
  obtain ⟨rfl, b1, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTx c metas signers ix w.progId) (progId := w.progId)
      bounds rfl hp
  obtain ⟨_, hTail⟩ := SvmPeel.bind_require_ok hTail
  obtain ⟨_, _, wa, _⟩ := AbstractToken2022VaultBase.vaultFlags (hCpi := defaultCpiHandler) b1 nd hTail
  have hFr : FrameSlots b1 5 3 b1.sPre post := fun x hLo hOut =>
    res.1.frameSlots x hLo (fun hIn => hOut (by
      rcases hIn with ⟨j, hj, _, hInSp⟩ | ⟨j, hj, _, hInSp⟩
      · exact Or.inl ⟨j, hj, nd j, hInSp⟩
      · exact Or.inr ⟨j, hj, nd j, hInSp⟩))
  have hRb := core_readback_slots b1 nd hFr (i := 1) (by decide) (by decide) wa
  have hFit : PortfolioHeader.size.toNat ≤ (b1.acct 1).data.size :=
    (show (b1.acct 1).data.size = portfolioLayout.totalSize.toNat from preG.stSize) ▸ (by decide)
  have hRead := hRb.readStruct (svm_codec PortfolioHeader) hFit
  rw [acctOrEmpty_of_lookup (hHit b1 ▸ hAfter)] at hRead
  exact ⟨b1, hRead.symm⟩

/-- Compiled `pvRequireExitGate` on `post` after Core Op 7 (`handleWithdrawCollateral`) implies the
exact post-debit exit IM gate (`payout = 0 ∨ totalIm = 0 ∨ totalIm ≤ VaultRealizedEquity / 5`) on
the committed LP portfolio `after`. -/
theorem withdrawCollateral_postExitGate_committed {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pKey : Pubkey} {post : SvmState} {after : ChainAcct} {payout : UInt64}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post)
    (hHit : ∀ b : TxSlotBundle c metas signers ix w.progId 7, pKey = b.key 1)
    (hAfter : (commitTx c metas signers post).accts pKey = some after)
    (hExit : ∀ b : TxSlotBundle c metas signers ix w.progId 7,
      pvRequireExitGate (b.dataPtr 1) payout post = .ok () post) :
    payout = 0 ∨ (pflOf after).totalIm = 0 ∨
      (pflOf after).totalIm.toNat ≤ VaultRealizedEquity after / 5 := by
  obtain ⟨b, hRd⟩ := withdrawCollateral_post_read_eq bounds run hHit hAfter
  unfold VaultRealizedEquity
  rw [← hRd]
  exact (exit_gate_compiled_spec (hExit b)).2.2

#print axioms core_withdrawCollateral_signed_delta
#print axioms core_setPortfolioMatcher_signed_delta
#print axioms core_initPortfolio_signed_stutter
#print axioms core_ins_rew_cpi_stutter
#print axioms withdrawCollateral_post_read_eq
#print axioms withdrawCollateral_postExitGate_committed

end Percolator.Verify.AbstractVaultLpCoreCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpCoreCpi."
