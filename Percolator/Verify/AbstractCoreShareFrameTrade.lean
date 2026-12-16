/-
  Percolator.Verify.AbstractCoreShareFrameTrade
  Derived companion share frame for the CPI-free trade-family Core opcodes (Issue #176).

  Ops 10 (`RefreshLeg`), 11 (`Trade`) and 17 (`ClaimResolved`) write only Dex / Market / Portfolio records.
  Their commit effects give the exact post-world and leave every other account untouched, so the dirty
  keys are typed Core records before and after and `sharesOf` is unchanged. Op 23 (`TradeWithMatcher`)
  also lets the matcher callee write its own context account. That account is not Core-owned, so it is
  preserved when its owner is tracked (`MatcherPreservesModule`: a tracked program never succeeds as a
  matcher callee, a static premise on the CPI handler) and cannot become a share record otherwise. Op 12
  (`Liquidate`) dirties only Core-owned records and 165-byte SPL token accounts.
-/
import Percolator.Verify.AbstractCoreShareFrame
import Percolator.Verify.AbstractCoreOp10Op11
import Percolator.Verify.AbstractCoreOp17
import Percolator.Verify.AbstractCoreOp23
import Percolator.Verify.AbstractCoreLiqBridge
import Percolator.Verify.AbstractCoreLiveFrameMatcher
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreShareFrameTrade

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCoreShareFrame Percolator.Verify.AbstractCoreOp10Op11
open Percolator.Verify.AbstractCoreOp17 Percolator.Verify.AbstractCoreOp23
open Percolator.Verify.AbstractCoreTradeBridge Percolator.Verify.TypedCoreMatcherHelpers
open Percolator.Verify.AbstractCoreLiveFrameMatcher Percolator.Verify.AbstractCoreLiqBridge

variable {progId : Pubkey} {c : AccountDb} {w : AbstractWorld} {metas : List TxAccMeta}
  {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState} {track : List Pubkey}

theorem refreshLeg_sharesFrame (hSep : CoreSep progId track) (hR : AbsRel progId c w)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨kD, kM, kP, d, _, m, _, p, _, hR', hD, hM, hP, _, _, _, _, _, _, _, _, hOth⟩ :=
    refresh_commit_effect hR hB hRun
  refine sharesOf_eq_of_typed (D := fun k => k = kD ∨ k = kM ∨ k = kP) hSep hR hR'
    (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr h)))) (fun k hk => ?_) (fun k hk => ?_)
  · rcases hk with rfl | rfl | rfl
    · exact .dex hD
    · exact .mkt hM
    · exact .pfl hP
  · rcases hk with rfl | rfl | rfl
    · exact .dex (mapUpdate_self _ _ _)
    · exact .mkt (mapUpdate_self _ _ _)
    · exact .pfl (mapUpdate_self _ _ _)

theorem trade_sharesFrame (hSep : CoreSep progId track) (hR : AbsRel progId c w)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨kD, kM, kL, kS, d, _, m, _, pL, _, pS, _, hR', hD, hM, hL, hS, hNe, _, _, _, _, _, _, _, _, _, hOth⟩ :=
    trade_commit_effect hR hB hRun
  refine sharesOf_eq_of_typed (D := fun k => k = kD ∨ k = kM ∨ k = kL ∨ k = kS) hSep hR hR'
    (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))))
    (fun k hk => ?_) (fun k hk => ?_)
  · rcases hk with rfl | rfl | rfl | rfl
    · exact .dex hD
    · exact .mkt hM
    · exact .pfl hL
    · exact .pfl hS
  · rcases hk with rfl | rfl | rfl | rfl
    · exact .dex (mapUpdate_self _ _ _)
    · exact .mkt (mapUpdate_self _ _ _)
    · exact .pfl ((mapUpdate_ne _ _ hNe).trans (mapUpdate_self _ _ _))
    · exact .pfl (mapUpdate_self _ _ _)

theorem claimResolved_sharesFrame (hSep : CoreSep progId track) (hR : AbsRel progId c w)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨kD, kM, kP, _, _, d, m, p, _, _, _, hR', hD, hM, hP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOth⟩ :=
    claim_resolved_commit_effect hR hB hRun
  refine sharesOf_eq_of_typed (D := fun k => k = kD ∨ k = kM ∨ k = kP) hSep hR hR'
    (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr h)))) (fun k hk => ?_) (fun k hk => ?_)
  · rcases hk with rfl | rfl | rfl
    · exact .dex hD
    · exact .mkt hM
    · exact .pfl hP
  · rcases hk with rfl | rfl | rfl
    · exact .dex (mapUpdate_self _ _ _)
    · exact .mkt (mapUpdate_self _ _ _)
    · exact .pfl (mapUpdate_self _ _ _)

theorem tradeWithMatcher_sharesFrame (hSep : CoreSep progId track)
    (hMod : ∀ q ∈ track, MatcherPreservesModule q hCpi) (hR : AbsRel progId c w)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨kD, kT, kL, kC, mktUpds, d, _, pT, _, pL, _, _, hR', hD, hT, hL, hNe, _, _, _, _, _, _, _, _, hNd,
    hMkts, hOth, mc, hMc, hMcOwn⟩ := matcher_commit_effect hR hB hPol hRun
  funext k
  by_cases hC : k = kC
  · subst hC
    by_cases hTr : mc.owner ∈ track
    · obtain ⟨a', ha', hO, hDt⟩ :=
        tradeWithMatcher_preserves_module_acct hB hPol hRun hMc hMcOwn (hMod _ hTr)
      simp only [sharesOf, hMc, ha', Option.bind_some, shareRecOf_congr hO hDt]
    · have hPre : sharesOf track c k = none :=
        sharesOf_none_of_owner fun a ha => Option.some.inj (ha.symm.trans hMc) ▸ hTr
      have hPost : sharesOf track (commitTx c metas signers post) k = none := by
        unfold sharesOf
        cases hLk : (commitTx c metas signers post).accts k with
        | none => rfl
        | some a' =>
          cases hS : shareRecOf track a' with
          | none => exact hS
          | some r =>
            obtain ⟨hIn, hSz, hMag⟩ := shareRecOf_some_facts hS
            exact absurd
              ((tradeWithMatcher_preserves_foreign_of_magic hB hPol hRun hMc hLk hMcOwn hSz hMag).1 ▸ hIn) hTr
      rw [hPre, hPost]
  · by_cases hDk : k = kD ∨ k = kT ∨ k = kL ∨ ∃ kv ∈ mktUpds, kv.1 = k
    · have hN : sharesOf track c k = none ∧ sharesOf track (commitTx c metas signers post) k = none := by
        rcases hDk with rfl | rfl | rfl | ⟨kv, hkv, rfl⟩
        · exact ⟨sharesOf_none_of_typed hR hSep (.dex hD),
            sharesOf_none_of_typed hR' hSep (.dex (mapUpdate_self _ _ _))⟩
        · exact ⟨sharesOf_none_of_typed hR hSep (.pfl hT),
            sharesOf_none_of_typed hR' hSep (.pfl ((mapUpdate_ne _ _ hNe).trans (mapUpdate_self _ _ _)))⟩
        · exact ⟨sharesOf_none_of_typed hR hSep (.pfl hL),
            sharesOf_none_of_typed hR' hSep (.pfl (mapUpdate_self _ _ _))⟩
        · exact ⟨sharesOf_none_of_typed hR hSep (.mkt (hMkts kv hkv).choose_spec.1),
            sharesOf_none_of_typed hR' hSep (.mkt (mapUpdateList_mem _ hNd hkv))⟩
      rw [hN.1, hN.2]
    · exact sharesOf_untouched (hOth k (fun h => hDk (Or.inl h)) (fun h => hDk (Or.inr (Or.inl h)))
        (fun h => hDk (Or.inr (Or.inr (Or.inl h)))) hC
        (fun kv hkv hEq => hDk (Or.inr (Or.inr (Or.inr ⟨kv, hkv, hEq⟩)))))

theorem liquidate_sharesFrame (hSep : CoreSep progId track) (hR : AbsRel progId c w)
    (hVaultSpl : ∀ d, w.dex (metaKeyOrZero metas 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hKind⟩ :=
    liq_commit_effect hR hVaultSpl hB hPol hRun
  funext k
  rcases hKind k with hU | ⟨hPre, hPost⟩
  · exact sharesOf_untouched hU
  · have h1 : sharesOf track c k = none := by
      unfold sharesOf
      cases hLk : c.accts k with
      | none => rfl
      | some a =>
        exact (hPre a hLk).elim (fun h => shareRecOf_untracked (h ▸ hSep.1)) shareRecOf_none_of_size165
    have h2 : sharesOf track (commitTx c metas signers post) k = none :=
      sharesOf_none_of_owner fun a ha => (hPost a ha).elim (fun h => h ▸ hSep.1) (fun h => h ▸ hSep.2.1)
    rw [h1, h2]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreShareFrameTrade."
end Percolator.Verify.AbstractCoreShareFrameTrade
