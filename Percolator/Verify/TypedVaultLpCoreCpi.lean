import Percolator.Verify.TypedVaultLpCoreFrame
/-! Compiled Core CPI deltas for `PercolatorVault`, `InsuranceModule`, and `RewardModule` (SPL & Token-2022). -/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpCoreCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs Percolator
open Percolator.Core.SimpleOps Percolator.Core.VaultOps Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedSimpleSpecs
open Percolator.Verify.TypedVaultSpecs Percolator.Verify.TypedToken2022Vault
open Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpCoreFrame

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
      capital := (pflOf (b.acct 1)).capital - byteArrayReadU64 ix 1 } at hHdr
    obtain ⟨after', hCom', hLegs⟩ := legs
    have hSame : after = after' := Option.some.inj (hCom.symm.trans hCom')
    have hPreEq : b.acct 1 = pre := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hHit, lookup]
    rw [← hHit] at hCom
    rw [hPreEq] at hOwn hSz hHdr
    have hHdrP : PortfolioHeader.read b.sPre (b.dataPtr 1) = pflOf pre := by
      have h := preG.stRead
      rw [hPreEq] at h
      exact h.symm
    rw [hHdrP] at hLe hIm
    have hCapSub : (pflOf after).capital.toNat =
        (pflOf pre).capital.toNat - (byteArrayReadU64 ix 1).toNat := by
      rw [hHdr]
      exact UInt64.toNat_sub_of_le _ _ hLe
    have hDeb : NegativeCollateralDelta pre after (byteArrayReadU64 ix 1) := by
      refine ⟨UInt64.lt_iff_toNat_lt.mp hPos, UInt64.le_iff_toNat_le.mp hLe,
        hOwn, hSz, hHdr, hCapSub, fun j => ?_, ?_⟩
      · rw [hSame, ← hPreEq]
        exact hLegs j j.isLt
      · rw [hCapSub, hHdr]
        exact hIm
    exact ⟨after, hCom, Or.inr hDeb,
      (OpenPortfolioAt.of_negativeCollateralDelta portfolio lookup hCom hDeb).1, hForeign⟩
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
    have hNePfl : fk ≠ b.pflKey := by
      intro hEq
      obtain ⟨old', hOld', hOwnP, _, _, _⟩ := hFresh b
      have hSame := Option.some.inj ((hEq ▸ hFk).symm.trans hOld')
      exact hNe (hFaOwn.symm.trans (hSame ▸ hOwnP))
    exact (hOthers fk hNePfl (fun hNone => by simp [hFk] at hNone)).trans hFk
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
    exact ⟨afterPfl, hCom, Or.inr hBind,
      (OpenPortfolioAt.of_matcherBindDelta portfolio lookup hCom hBind).1, hForeign⟩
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
  have hNe : pKey ≠ b.pflKey := by
    intro hEq
    obtain ⟨oldP, hOldP, _, hZ, _⟩ := hFresh b
    cases Option.some.inj ((hEq ▸ lookup).symm.trans hOldP)
    exact (by decide : MAGIC_PORTFOLIO ≠ 0) (live.2.2.symm.trans hZ)
  have hKeep := (hOthers pKey hNe (fun hNone => by simp [lookup] at hNone)).trans lookup
  refine ⟨hKeep, portfolio.of_lookup_eq (hKeep.trans lookup.symm), ?_⟩
  intro fk fa hFk hMag
  have hNeK : fk ≠ b.pflKey := by
    intro hEq
    obtain ⟨oldP, hOldP, _, hZ, _⟩ := hFresh b
    cases Option.some.inj ((hEq ▸ hFk).symm.trans hOldP)
    exact hMag hZ
  exact (hOthers fk hNeK (fun hNone => by simp [hFk] at hNone)).trans hFk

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
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hOp
  rcases hOp with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨b, _, _, _, _, _, preG, res, _⟩ :=
      handleDepositInsurance_gen_noWrap bounds hPol w.hProgNe2022 run
    exact core_market_vault_op_preserves hProgNeSpl portfolio lookup preG res
  · obtain ⟨b, _, _, _, _, _, _, _, _, preG, res⟩ :=
      handleWithdrawInsurance_gen bounds hPol w.hProgNe2022 run
    exact core_market_vault_op_preserves hProgNeSpl portfolio lookup preG res
  · obtain ⟨b, _, _, _, _, _, _, _, _, preG, res, _⟩ :=
      handleClaimReward_complete bounds hPol w.hProgNe2022 run
    exact core_market_vault_op_preserves hProgNeSpl portfolio lookup preG res
  · obtain ⟨b, _, _, _, _, _, preG, res⟩ :=
      handleDepositBuffer_gen bounds hPol w.hProgNe2022 run
    exact core_market_vault_op_preserves hProgNeSpl portfolio lookup preG res
  · obtain ⟨b, _, _, _, _, _, _, _, _, preG, res⟩ :=
      handleWithdrawBuffer_gen bounds hPol w.hProgNe2022 run
    exact core_market_vault_op_preserves hProgNeSpl portfolio lookup preG res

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
  svm_peel_named hTail as [_, _, stateWr]
  have wa : metaIsWritable metas (b1.key 1) = true :=
    (ConstructiveChainAuto.slotFacts b1 (by decide) (nd 1)).writable.mp stateWr
  have hFr : FrameSlots b1 5 3 b1.sPre post := fun x hLo hOut =>
    res.1.frameSlots x hLo (fun hIn => hOut (by
      rcases hIn with ⟨j, hj, _, hInSp⟩ | ⟨j, hj, _, hInSp⟩
      · exact Or.inl ⟨j, hj, nd j, hInSp⟩
      · exact Or.inr ⟨j, hj, nd j, hInSp⟩))
  have hRb := core_readback_slots b1 nd hFr (i := 1) (by decide) (by decide) wa
  have hFit : PortfolioHeader.size.toNat ≤ (b1.acct 1).data.size := by
    have hSz : (b1.acct 1).data.size = portfolioLayout.totalSize.toNat := preG.stSize
    rw [hSz]
    decide
  have hRead := hRb.readStruct (svm_codec PortfolioHeader) hFit
  have hSame : after = (commitTx c metas signers post).acctOrEmpty (b1.key 1) := by
    unfold Chain.acctOrEmpty
    rw [← hHit b1, hAfter]
  exact ⟨b1, hSame ▸ hRead.symm⟩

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
  have hEx := hExit b
  unfold pvRequireExitGate at hEx
  svm_symexec hEx
  have hCap : post.readU64 (b.dataPtr 1 + PflOff.capital) = (pflOf after).capital :=
    congrArg PortfolioHeader.capital hRd
  have hLock : post.readU64 (b.dataPtr 1 + PflOff.totalLockedMm) = (pflOf after).totalLockedMm :=
    congrArg PortfolioHeader.totalLockedMm hRd
  have hIm : post.readU64 (b.dataPtr 1 + PflOff.totalIm) = (pflOf after).totalIm :=
    congrArg PortfolioHeader.totalIm hRd
  rw [hCap, hLock] at hadd
  rw [hCap, hLock, hIm] at hreq
  rcases hreq with (hP0 | hIm0) | hLe
  · exact Or.inl hP0
  · exact Or.inr (Or.inl hIm0)
  · right
    right
    have hDiv := UInt64.le_iff_toNat_le.mp hLe
    rw [UInt64.toNat_div, MathAuto.toNat_add_eq hadd] at hDiv
    exact hDiv

#print axioms core_withdrawCollateral_signed_delta
#print axioms core_setPortfolioMatcher_signed_delta
#print axioms core_initPortfolio_signed_stutter
#print axioms core_ins_rew_cpi_stutter
#print axioms withdrawCollateral_post_read_eq
#print axioms withdrawCollateral_postExitGate_committed

end Percolator.Verify.TypedVaultLpCoreCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpCoreCpi."
