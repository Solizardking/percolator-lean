import Percolator.Verify.AbstractOpenStepReadback
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.AbstractOpenOwnerSimpleVault
import Percolator.Verify.AbstractOpenOwnerKernelRules
import Percolator.Verify.AbstractOpenOwnerMatcherPrefix
import LeanSVM.Verify.Hygiene

/-!
  `Percolator.Verify.AbstractOpenStepOracleMatcher` — Step-indexed equity and open-portfolio
  deltas for simple/vault ops, `updateOracle`, and `handleTradeWithMatcher`.
-/

namespace Percolator.Verify.AbstractOpenStepOracleMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math FrameAuto AgaveAuto TxCommitFrame
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreNoninterference
open Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractCoreExactRules
open Percolator.Verify.TypedSimpleWire Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractOpenOwnerSimpleVault Percolator.Verify.AbstractOpenOwnerKernelRules
open Percolator.Verify.AbstractOpenOwnerMatcherPrefix Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.AbstractOpenStepDefs
open Percolator.Verify.AbstractOpenStepFrames
open Percolator.Verify.AbstractOpenStepMatcherLoop Percolator.Verify.AbstractOpenStepReadback

/-- Direct non-existential delta for all 15 simple and vault Core operations when the portfolio
owner did not sign. -/
inductive SimpleVaultDelta (op : LiveOp) (ix : ByteArray) : ChainAcct → ChainAcct → Prop where
  | dataUnchanged {before after : ChainAcct} (hOwn : after.owner = before.owner) (hData : after.data = before.data) :
      SimpleVaultDelta op ix before after
  | unsignedDeposit {before after : ChainAcct} (hOp : op = .depositCollateral)
      (hCredit : PositiveCollateralDelta before after (byteArrayReadU64 ix 1)) : SimpleVaultDelta op ix before after

theorem SimpleVaultDelta.preserves_open {progId dexKey ownerKey : Pubkey} {c c' : AccountDb}
    {op : LiveOp} {ix : ByteArray} {pKey : Pubkey} {before after : ChainAcct}
    (hOpen : OpenPortfolioAt progId dexKey ownerKey c pKey) (hPre : c.accts pKey = some before)
    (hPost : c'.accts pKey = some after) (hD : SimpleVaultDelta op ix before after) :
    OpenPortfolioAt progId dexKey ownerKey c' pKey := by
  cases hD with
  | dataUnchanged hOwn hData =>
    obtain ⟨_, ha, fields⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPre)
    exact ⟨after, hPost, by simpa only [IsPflAcct, pflOf, hOwn, hData] using fields⟩
  | unsignedDeposit _ hCredit => exact hOpen.of_positiveCollateralDelta hPre hPost hCredit

theorem SimpleVaultDelta.equity_rule {op : LiveOp} {ix : ByteArray} {before after : ChainAcct}
    (hD : SimpleVaultDelta op ix before after) :
    (portfolioEquity after = portfolioEquity before ∧ ∀ j : Fin 8, legEquity after j = legEquity before j) ∨
    ∃ amount : UInt64, 0 < amount.toNat ∧ portfolioEquity after = portfolioEquity before + amount.toNat ∧
      ∀ j : Fin 8, legEquity after j = legEquity before j + amount.toNat := by
  cases hD with
  | dataUnchanged _ hData =>
    left
    cases before
    cases after
    cases hData
    exact ⟨rfl, fun _ => rfl⟩
  | unsignedDeposit _ hCr =>
    obtain ⟨hPos, _, _, hHdr, hCap, hLegs⟩ := hCr
    have hTot : (pflOf after).totalLockedMm = (pflOf before).totalLockedMm := by rw [hHdr]
    have hSum : sumLegPosPnl after = sumLegPosPnl before :=
      congrArg List.sum (List.map_congr_left fun j hj => congrArg (·.posPnl.toNat) (hLegs ⟨j, List.mem_range.mp hj⟩))
    refine Or.inr ⟨byteArrayReadU64 ix 1, hPos, by
        unfold portfolioEquity
        rw [hCap, hTot, hSum]
        omega, fun j => by
        unfold legEquity
        rw [hCap, hLegs j]
        omega⟩

/-- Direct step-indexed classification of all 15 simple and vault Core operations for any open
portfolio without owner signature. -/
theorem open_simple_and_vault_step_delta {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {ownerKey pflKey : Pubkey} {pre : ChainAcct}
    {sPost : SvmState} {hCpi : VerifyCpiHandler} {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher, .depositCollateral, .withdrawCollateral,
      .depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey) (hPre : c.accts pflKey = some pre)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ after, (commitTx c metas signers sPost).accts pflKey = some after ∧ SimpleVaultDelta o ix pre after := by
  obtain ⟨_, after, hBefore, hAfter, hDelta⟩ := open_simple_and_vault_exact_delta scope hOpen hNoSign hB hPol h22 hRun
  cases Option.some.inj (hBefore.symm.trans hPre)
  exact ⟨after, hAfter, hDelta.elim (fun h => h ▸ .dataUnchanged rfl rfl)
    (fun h => h.elim (fun hLam => .dataUnchanged hLam.2.1 hLam.1) (fun ⟨hOp, hCred⟩ => .unsignedDeposit hOp hCred))⟩

/-- Real-step oracle funding, mark-snap, and ADL k-accumulator rule on the real transaction. -/
theorem updateOracle_real_market_rule {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hRun : LiveOp.updateOracle.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas signers ix w.progId 2) (mPre mPost : ChainAcct),
      c.accts (b.key 0) = some mPre ∧ (commitTx c metas signers sPost).accts (b.key 0) = some mPost ∧
      OracleRules b.sPre ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ (mktOf mPre) (mktOf mPost) := by
  obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
  rw [← commit]
  obtain ⟨b, mPre, hPre, _⟩ := (oracle_effect hB run).1
  obtain ⟨_, hSz, _, hWr, hVm, hMem⟩ := (oracle_effect hB run).2 b mPre hPre
  have hRoom := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId
    defaultCpiHandler (k := 400) (by decide)
  obtain ⟨_, _, _, _, hUnp, hRule⟩ := oracle_funding_and_snap_rule hRoom
    (show b.tx.sPre.stackSp - 40 ≠ 0 from by
      change STACK_MEM_HI - 40 ≠ 0
      decide) run
  obtain ⟨_, b', hMktEq, _, hIxEq, _⟩ := TypedAccounts.Lifecycle.UpdateOracleAccs.unpack_sound hB hUnp
  have hSlot0 : b'.tx.slotPtr 0 = b.tx.slotPtr 0 := rfl
  have hSpecsEq : b'.tx.specs = b.tx.specs := rfl
  subst hMktEq hIxEq
  have hAcctEq : b.tx.acct 0 = mPre := AgaveAuto.acctOrEmpty_eq_of_lookup hPre
  have hFits : Market.size.toNat ≤ (b.tx.acct 0).data.size := by
    rw [hAcctEq, hSz]
    exact Nat.le_refl _
  have hMktPre : Market.read b.tx.sPre (b.tx.dataPtr 0) = mktOf mPre :=
    (hAcctEq ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) hFits).symm
  have frame : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0]) :=
    hMem.weaken fun _ hx => in_slot_dirty (b.allNonDup 0) (by simp) hPre hSz hx
  have rb := (readback_of_header ⟨b.allNonDup 0, hWr⟩ (b.tx.hdr_unchanged_of_inDirtyDataSlots frame (b.allNonDup 0))).1
  obtain ⟨mPost, hPost⟩ : ∃ mPost, (commitTx c metas signers t).accts (b.tx.key 0) = some mPost := ⟨_, rb.lookup⟩
  have hPostOr : (commitTx c metas signers t).acctOrEmpty (b.tx.key 0) = mPost :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hPost
  have hAft : (afterAccsPtr ACC_MEM_LO b.tx.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.tx.specs :=
    b.tx.validInput.accPtr_toNat (Nat.le_refl _)
  have hNw := b.tx.validInput.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hNw8 : (afterAccsPtr ACC_MEM_LO b.tx.specs).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
    rw [hAft, h8]
    omega
  have hAdd : (afterAccsPtr ACC_MEM_LO b.tx.specs + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.tx.specs + 8 := by
    rw [MathAuto.toNat_add_eq hNw8, hAft, h8]
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hMktPost : mktOf ((commitTx c metas signers t).acctOrEmpty (b.tx.key 0)) = Market.read t (b.tx.dataPtr 0) :=
    rb.readStruct (svm_codec Market) hFits
  have hVix : SpanValid (afterAccsPtr ACC_MEM_LO b.tx.specs + 8) (UInt64.ofNat ix.size) := ⟨by omega, by omega⟩
  refine ⟨b.tx, mPre, mPost, hPre, hPost, ?_⟩
  rw [← hMktPre, ← hPostOr, hMktPost]
  exact hRule (hSlot0 ▸ hVm) (hSpecsEq ▸ hVix)

theorem updateOracle_open_data_unchanged {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct}
    {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (hPre : c.accts pKey = some pre)
    (hB : AgaveTxBounds c metas signers ix) (hRun : LiveOp.updateOracle.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ after : ChainAcct, (commitTx c metas signers sPost).accts pKey = some after ∧
      after.owner = pre.owner ∧ after.data = pre.data := by
  obtain ⟨t, run, commit⟩ := simple_default_run (by simp) hRun
  rw [← commit]
  obtain ⟨b, a, ha, _⟩ := (oracle_effect hB run).1
  obtain ⟨_, sz, _, _, _, mem⟩ := (oracle_effect hB run).2 b a ha
  have hNe : pKey ≠ b.tx.key 0 := fun eq => by
    obtain ⟨_, hOld, live, _⟩ := hOpen
    exact (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat)
      (sz.symm.trans ((Option.some.inj ((eq ▸ hOld).symm.trans ha)) ▸ live.2.1))
  have frame : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0]) :=
    mem.weaken fun _ hx => in_slot_dirty (b.allNonDup 0) (by simp) ha sz hx
  have hUnch := b.tx.commitTx_untouched_of_memStackOr rfl (frame.weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots)
    (fun i _ same hMem => hNe (same.symm.trans (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hMem)))))
    (fun hMiss => by simp [hPre] at hMiss)
  exact ⟨pre, hUnch.trans hPre, rfl, rfl⟩

theorem handleTradeWithMatcher_step_equity
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ after : ChainAcct, (commitTx c metas signers sPost).accts pKey = some after ∧
      (after = pre ∨
        ∃ (hM7 : 7 ≤ metas.length),
          let k := (byteArrayRead ix 1).toNat
          1 ≤ k ∧ k ≤ 8 ∧ 6 + k ≤ metas.length ∧ pKey = (metas.get ⟨3, by omega⟩).key ∧
          (pflOf pre).matcherCtx ≠ Pubkey.zero ∧
          (PortfolioInactiveZeroPnl pre →
            MatcherBasketEquityRule c metas ix
              (matcherRespAt sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5))) k 0
              (PortfolioSnap.ofAcct pre) (PortfolioSnap.ofAcct after) ∧
            PortfolioInactiveZeroPnl after)) := by
  have hAuth := AbstractTradeAndLiqSpecs.handleTradeWithMatcher_auth_spec hB hCpi hRun
  obtain ⟨ctx⟩ := openMatcherPrefix hB hPol hRun
  let b := fullBundle hB w.progId
  have hkNatEq : ctx.k8.toUInt64.toNat = (byteArrayRead ix 1).toNat := by
    rw [ctx.hkByte]
    simp [TxBuilderAuto.byteArrayReadU8]
  have hMktPre : ∀ j (hj : j < ctx.k8.toUInt64.toNat), (0 : UInt64).toNat ≤ j → Market.read ctx.settlePre
      (b.dataPtr (6 + j)) = mktOf (c.acctOrEmpty (metas.get ⟨6 + j,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) ctx.hMLen⟩).key) := fun j hj _ =>
    (Market.read_eq_of_mem_agree (owned_valid' (ctx.hMkts j hj)) fun _ hx =>
      (cleanSlotData b ctx.hSettleMemPre (ctx.hMkts j hj).nd (by simp +arith)
        (ctx.hMkts j hj).fits hx).symm).trans
      (pre_market_read b (ctx.hMkts j hj).nd (ctx.hMkts j hj).fits).symm
  obtain ⟨_, hLpLoop, hLoopMem⟩ := settleMatcherOffersLoop_equity hB b (i := 0) (k := ctx.k8.toUInt64)
    (Nat.zero_le _) ctx.hk8Nat ctx.hMLen ctx.hIxFit ctx.hArgsFit ctx.hCtxMkt ctx.hMktHi ctx.hSpLo5600 ctx.hSpHi
    ctx.hSettleC0 ctx.hSettleC1 ctx.hSettleC2 ctx.hSettleC3 ctx.hSettleC4 ctx.hNd5 ctx.hMcSz
    (ctx.hSettleMemPre.weaken fun _ ⟨j, hj, r⟩ => ⟨j, (List.mem_singleton.mp hj) ▸ List.mem_cons_self, r⟩)
    ctx.dex ctx.taker ctx.lp ctx.hMkts hMktPre (fun j _ => ctx.hSettleMktArr j) ctx.hTail
  have hLoopStack := AbstractTradeWire3.MemBelowBoundOr.to_memStackOr
    (Nat.le_trans ctx.hArgsFit (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans ctx.hCtxMkt (Nat.le_trans (Nat.le_add_right _ _) ctx.hMktHi)))) hLoopMem
  have hMLen := ctx.hMLen
  have hM7 : 7 ≤ metas.length := Nat.le_trans (Nat.add_le_add_left ctx.hk1Nat 6) hMLen
  obtain ⟨bAuth, _, _, _, hSigned, ⟨_, hTAOld, _, hTAOwn⟩, ⟨_, hLpAOld, _, _, hEn⟩, _⟩ := hAuth
  by_cases hTgt : pKey = (metas.get ⟨3, by omega⟩).key
  · have hKey3 : b.key ⟨3, by omega⟩ = pKey := hTgt.symm
    have hLpPreEq : b.acct ⟨3, by omega⟩ = pre := AgaveAuto.acctOrEmpty_eq_of_lookup (hKey3 ▸ lookup)
    obtain ⟨after, hLk, hSnapPost, hCleanPost⟩ := commit_portfolio_snap b ctx.lp.nd ctx.lp.wr ctx.lp.fits
      (hdr_unchanged_of_memStackOr_dirtyDataSlots b (ctx.hSettleMemPre.trans_union hLoopStack) ctx.lp.nd (by simp))
    have hSnapPre := pre_portfolio_snap b ctx.lp.nd ctx.lp.fits
    obtain ⟨_, _, _, _, hCleanPre⟩ := pre_portfolio_read b ctx.lp.nd ctx.lp.fits
    obtain ⟨hHdrEq, hLegsEq⟩ := AbstractKernelInvPfl.portfolioReads (owned_valid' ctx.lp)
      fun x hx => (cleanSlotData b ctx.hSettleMemPre ctx.lp.nd (by simp) ctx.lp.fits hx).symm
    have hEnPre : (pflOf pre).matcherCtx ≠ Pubkey.zero := by
      rw [show bAuth.key 3 = pKey from hTgt.symm, lookup] at hLpAOld
      cases Option.some.inj hLpAOld
      exact hEn
    refine ⟨after, hTgt.symm ▸ hLk, Or.inr ⟨hM7, hkNatEq ▸ ctx.hk1Nat, hkNatEq ▸ ctx.hk8Nat, hkNatEq ▸ hMLen,
      hTgt, hEnPre, fun hC => ?_⟩⟩
    obtain ⟨hRule, hCEnd⟩ := hLpLoop ((hCleanPre.mp (hLpPreEq ▸ hC)).of_legs_eq hLegsEq)
    rw [PortfolioSnap.ofState_eq_of_parts hHdrEq hLegsEq, ← hSnapPre, hLpPreEq, ← hSnapPost, hkNatEq] at hRule
    exact ⟨hRule, hCleanPost.mpr hCEnd⟩
  · have hTotMem : MemStackOr b.sPre sPost
        (b.inDirtySlots (5 :: 0 :: 1 :: 3 :: (List.range ctx.k8.toUInt64.toNat).map (6 + ·))) :=
      (ctx.hSettleMemPre.trans_union hLoopStack).weaken fun _ hit => hit.elim
        (fun ⟨j, hj, r⟩ => ⟨j, (List.mem_singleton.mp hj) ▸ List.mem_cons_self, r⟩)
        (fun hit => let ⟨j, hj, r⟩ := b.inDirtyDataSlots_sub_inDirtySlots hit
          ⟨j, List.mem_cons_of_mem _ hj, r⟩)
    obtain ⟨_, oldLk, live, _, hOwnKey⟩ := id hOpen
    cases Option.some.inj (oldLk.symm.trans lookup)
    have hTakerNe : b.key ⟨1, by omega⟩ ≠ pKey := fun hEq => by
      rw [show bAuth.key 1 = pKey from hEq, lookup] at hTAOld
      cases Option.some.inj hTAOld
      exact hNoSign ((hOwnKey.symm.trans hTAOwn) ▸ hSigned)
    have hUntouched := b.commitTx_untouched_of_memStackOr (key := pKey) rfl hTotMem (fun j _ hEq hit => by
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hit
      rcases hit with h5 | h0 | h1 | h3 | ⟨m, hm, h6m⟩
      · have hJ5 : j = ⟨5, by omega⟩ := Fin.ext h5
        rw [hJ5] at hEq
        exact ctx.hProg4Ne (ctx.hMcOwnEq.symm.trans
          ((Option.some.inj (lookup.symm.trans (hEq ▸ ctx.hMcSome))) ▸ live.1))
      · exact sized_slot_ne_open hOpen lookup b ctx.dex (by decide) ((Fin.ext h0 : j = ⟨0, by omega⟩) ▸ hEq)
      · exact hTakerNe ((Fin.ext h1 : j = ⟨1, by omega⟩) ▸ hEq)
      · have hJ3 : j = ⟨3, by omega⟩ := Fin.ext h3
        exact hTgt (hJ3 ▸ hEq).symm
      · exact sized_slot_ne_open hOpen lookup b (ctx.hMkts m hm) (by decide)
          ((Fin.ext h6m.symm : j = ⟨6 + m, by omega⟩) ▸ hEq)) (fun hMiss => by simp [lookup] at hMiss)
    exact ⟨pre, hUntouched.trans lookup, Or.inl rfl⟩

end Percolator.Verify.AbstractOpenStepOracleMatcher

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepOracleMatcher."
