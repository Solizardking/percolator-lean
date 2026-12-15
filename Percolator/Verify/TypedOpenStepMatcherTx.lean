import Percolator.Verify.TypedOpenStepReadback
import Percolator.Verify.AbstractOpenOwnerMatcherPrefix

namespace Percolator.Verify.TypedOpenStepMatcherTx
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open LeanSVM.Input LeanSVM.CPI FrameAuto HandlerAuto TxCommitAuto CpiInvokeAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractOpenOwnerMatcherPrefix
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedOpenStepTradeDefs Percolator.Verify.TypedOpenStepTradeM01
open Percolator.Verify.TypedOpenStepMatcherLoop Percolator.Verify.TypedOpenStepReadback

theorem handleTradeWithMatcher_step_equity
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {sPost : SvmState}
    {hCpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ after : ChainAcct, (commitTx c metas signers sPost).accts pKey = some after ∧
      (after = pre ∨
        ∃ (hM7 : 7 ≤ metas.length),
          let k := (byteArrayRead ix 1).toNat
          1 ≤ k ∧ k ≤ 8 ∧ 6 + k ≤ metas.length ∧
          pKey = (metas.get ⟨3, by omega⟩).key ∧
          (pflOf pre).matcherCtx ≠ Pubkey.zero ∧
          (PortfolioInactiveZeroPnl pre →
            MatcherBasketEquityRule c metas ix
              (matcherRespAt sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5))) k 0
              (PortfolioSnap.ofAcct pre) (PortfolioSnap.ofAcct after) ∧
            PortfolioInactiveZeroPnl after)) := by
  have hAuth := TypedTradeAndLiqSpecs.handleTradeWithMatcher_auth_spec hB hCpi hRun
  obtain ⟨ctx⟩ := openMatcherPrefix hB hPol hRun
  let b := fullBundle hB w.progId
  have hkNatEq : ctx.k8.toUInt64.toNat = (byteArrayRead ix 1).toNat := by
    rw [ctx.hkByte]
    simp [TxBuilderAuto.byteArrayReadU8]
  have hMktPre : ∀ j (hj : j < ctx.k8.toUInt64.toNat), (0 : UInt64).toNat ≤ j →
      Market.read ctx.settlePre (b.dataPtr (6 + j)) =
        mktOf (c.acctOrEmpty (metas.get ⟨6 + j, by
          have := ctx.hMLen
          omega⟩).key) := by
    intro j hj _
    have mktj := ctx.hMkts j hj
    have hEq := Market.read_eq_of_mem_agree (owned_valid' mktj) fun x hx =>
      (cleanSlotData b ctx.hSettleMemPre mktj.nd (by simp +arith) mktj.fits hx).symm
    exact hEq.trans (pre_market_read b mktj.nd mktj.fits).symm
  obtain ⟨_, hLpLoop, hLoopMem⟩ := settleMatcherOffersLoop_equity hB b (i := 0) (k := ctx.k8.toUInt64)
    (Nat.zero_le _) ctx.hk8Nat ctx.hMLen ctx.hIxFit ctx.hArgsFit ctx.hCtxMkt ctx.hMktHi ctx.hSpLo5600 ctx.hSpHi
    ctx.hSettleC0 ctx.hSettleC1 ctx.hSettleC2 ctx.hSettleC3 ctx.hSettleC4 ctx.hNd5 ctx.hMcSz
    (ctx.hSettleMemPre.weaken fun _ ⟨j, hj, r⟩ => ⟨j, (List.mem_singleton.mp hj) ▸ List.mem_cons_self, r⟩)
    ctx.dex ctx.taker ctx.lp ctx.hMkts hMktPre (fun j _ => ctx.hSettleMktArr j) ctx.hTail
  have hLoopStack := TypedTradeWire3.MemBelowBoundOr.to_memStackOr
    (Nat.le_trans ctx.hArgsFit (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans ctx.hCtxMkt (Nat.le_trans (Nat.le_add_right _ _) ctx.hMktHi)))) hLoopMem
  have hMLen := ctx.hMLen
  by_cases hTgt : pKey = (metas.get ⟨3, by omega⟩).key
  · have hLpPreEq : b.acct ⟨3, by omega⟩ = pre := by
      have hKey : b.key ⟨3, by omega⟩ = pKey := hTgt.symm
      exact AgaveAuto.acctOrEmpty_eq_of_lookup (hKey ▸ lookup)
    have hLpHdr : AccMemUnchanged b.sPre sPost (b.slotPtr 3) 88 :=
      hdr_unchanged_of_memStackOr_dirtyDataSlots b (ctx.hSettleMemPre.trans_union hLoopStack) ctx.lp.nd (by simp)
    obtain ⟨after, hLk, hSnapPost, hCleanPost⟩ := commit_portfolio_snap b ctx.lp.nd ctx.lp.wr ctx.lp.fits hLpHdr
    have hSnapPre := pre_portfolio_snap b ctx.lp.nd ctx.lp.fits
    obtain ⟨_, _, _, _, hCleanPre⟩ := pre_portfolio_read b ctx.lp.nd ctx.lp.fits
    have hSettleEq : PortfolioSnap.ofState ctx.settlePre (b.dataPtr 3) = PortfolioSnap.ofState b.sPre (b.dataPtr 3) ∧
        (InactiveLegsZeroPnl ctx.settlePre (b.dataPtr 3) ↔ InactiveLegsZeroPnl b.sPre (b.dataPtr 3)) := by
      have hAgree : ∀ x, inSpan (b.dataPtr 3) PflOff.size x → ctx.settlePre.mem x = b.sPre.mem x :=
        fun x hx => cleanSlotData b ctx.hSettleMemPre ctx.lp.nd (by simp) ctx.lp.fits hx
      have hHdrV : SpanValid (b.dataPtr 3) PortfolioHeader.size :=
        ⟨(owned_valid' ctx.lp).1, Nat.le_trans
          (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _)
          (owned_valid' ctx.lp).2⟩
      have hHdrEq : PortfolioHeader.read ctx.settlePre (b.dataPtr 3) = PortfolioHeader.read b.sPre (b.dataPtr 3) :=
        PortfolioHeader.read_eq_of_mem_agree hHdrV fun x hx =>
          (hAgree x ⟨hx.1, Nat.lt_of_lt_of_le hx.2
            (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _)⟩).symm
      have hLegsEq : ∀ j : UInt64, j.toNat < 8 →
          Leg.read ctx.settlePre (legPtrAt (b.dataPtr 3) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 3) j) := by
        intro j hj
        have hVL : SpanValid (legPtrAt (b.dataPtr 3) j) Leg.size := by
          rw [← legLayout_ptr]
          exact Specs.legLayout.elemSpan_valid (owned_valid' ctx.lp) hj
        exact Leg.read_eq_of_mem_agree hVL fun x hx =>
          (hAgree x (Specs.legLayout.elemSpan_sub_totalSpan (owned_valid' ctx.lp) hj
            ((legLayout_ptr _ _).symm ▸ hx))).symm
      exact ⟨PortfolioSnap.ofState_eq_of_parts hHdrEq hLegsEq,
        ⟨fun hc => hc.of_legs_eq fun j hj => (hLegsEq j hj).symm, fun hc => hc.of_legs_eq hLegsEq⟩⟩
    obtain ⟨bAuth, _, _, _, _, _, ⟨lpA, hLpAOld, _, _, hEn⟩, _⟩ := hAuth
    have hEnPre : (pflOf pre).matcherCtx ≠ Pubkey.zero := by
      have hKeyA : bAuth.key 3 = pKey := hTgt.symm
      rw [hKeyA, lookup] at hLpAOld
      cases Option.some.inj hLpAOld
      exact hEn
    have hM7 : 7 ≤ metas.length := Nat.le_trans (Nat.add_le_add_left ctx.hk1Nat 6) hMLen
    refine ⟨after, hTgt.symm ▸ hLk, Or.inr ⟨hM7, hkNatEq ▸ ctx.hk1Nat, hkNatEq ▸ ctx.hk8Nat, hkNatEq ▸ hMLen,
      hTgt, hEnPre, fun hC => ?_⟩⟩
    obtain ⟨hRule, hCEnd⟩ := hLpLoop (hSettleEq.2.mpr (hCleanPre.mp (hLpPreEq ▸ hC)))
    rw [hSettleEq.1, ← hSnapPre, hLpPreEq, ← hSnapPost, hkNatEq] at hRule
    exact ⟨hRule, hCleanPost.mpr hCEnd⟩
  · have hTotMem : MemStackOr b.sPre sPost
        (b.inDirtySlots (5 :: 0 :: 1 :: 3 :: (List.range ctx.k8.toUInt64.toNat).map (6 + ·))) :=
      (ctx.hSettleMemPre.trans_union hLoopStack).weaken fun _ hit => hit.elim
        (fun ⟨j, hj, r⟩ => ⟨j, (List.mem_singleton.mp hj) ▸ List.mem_cons_self, r⟩)
        (fun hit => by
          obtain ⟨j, hj, r⟩ := b.inDirtyDataSlots_sub_inDirtySlots hit
          exact ⟨j, List.mem_cons_of_mem _ hj, r⟩)
    obtain ⟨old, oldLk, live, _, hOwnKey⟩ := id hOpen
    cases Option.some.inj (oldLk.symm.trans lookup)
    obtain ⟨bAuth, _, _, _, hSigned, ⟨tA, hTAOld, _, hTAOwn⟩, _, _⟩ := hAuth
    have hTakerNe : b.key ⟨1, by omega⟩ ≠ pKey := fun hEq => by
      have hKeyA : bAuth.key 1 = pKey := hEq
      rw [hKeyA, lookup] at hTAOld
      cases Option.some.inj hTAOld
      exact hNoSign ((hOwnKey.symm.trans hTAOwn) ▸ hSigned)
    have hUntouched := b.commitTx_untouched_of_memStackOr (key := pKey) rfl hTotMem (fun j _ hEq hit => by
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hit
      rcases hit with h5 | h0 | h1 | h3 | ⟨m, hm, h6m⟩
      · have hJ5 : j = ⟨5, by omega⟩ := Fin.ext h5
        rw [hJ5] at hEq
        have hOrig := Option.some.inj (lookup.symm.trans (hEq ▸ ctx.hMcSome))
        exact ctx.hProg4Ne (ctx.hMcOwnEq.symm.trans (hOrig ▸ live.1))
      · exact sized_slot_ne_open hOpen lookup b ctx.dex (by decide) ((Fin.ext h0 : j = ⟨0, by omega⟩) ▸ hEq)
      · exact hTakerNe ((Fin.ext h1 : j = ⟨1, by omega⟩) ▸ hEq)
      · have hJ3 : j = ⟨3, by omega⟩ := Fin.ext h3
        exact hTgt (hJ3 ▸ hEq).symm
      · exact sized_slot_ne_open hOpen lookup b (ctx.hMkts m hm) (by decide)
          ((Fin.ext h6m.symm : j = ⟨6 + m, by omega⟩) ▸ hEq))
      (fun hMiss => by simp [lookup] at hMiss)
    exact ⟨pre, hUntouched.trans lookup, Or.inl rfl⟩

#print axioms handleTradeWithMatcher_step_equity
end Percolator.Verify.TypedOpenStepMatcherTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepMatcherTx."
