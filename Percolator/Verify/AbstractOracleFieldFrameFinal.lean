import Percolator.Verify.AbstractOracleFieldIdK
import Percolator.Verify.AbstractOracleFieldSimpleOps
import Percolator.Verify.AbstractOracleFieldTrade
import Percolator.Verify.AbstractOracleFieldDmp
import Percolator.Verify.AbstractOracleFieldLiq

/-!
# Op 23 (`tradeWithMatcher`) & Complete 21-Op Dispatcher Oracle-Field Frame (Issue #139)

Across all 21 live operations of `Core.dispatch`, only op 2 (`createMarket`) and op 4
(`updateOracle`) can modify a surviving market's `markPrice`, `kLong`, `kShort`, or
`lastOracleSlot`, and op 4 requires `oracleAuth` + strict slot progression.
-/

namespace Percolator.Verify.AbstractOracleFieldFrameFinal

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractCoreExactRules
open Percolator.Verify.AbstractCoreLiveInsBuf Percolator.Verify.AbstractCoreLiveClaim
open Percolator.Verify.AbstractCoreLiveTradeCore Percolator.Verify.AbstractOracleFieldIdK
open Percolator.Verify.AbstractOracleFieldSimpleOps Percolator.Verify.AbstractOracleFieldTrade
open Percolator.Verify.AbstractOracleFieldDmp Percolator.Verify.AbstractOracleFieldLiq
open Percolator.Verify.AbstractTradeWire3 LeanSVM.Verify.AgaveAuto
  LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.CpiInvokeAuto

private theorem tradeDispatch_qoracle {d m pL pS args : Ptr} {mode : UInt8} (tl : Bool) (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (room : StackRoom s 3368)
    (h : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
          else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () s') : QOracle m s s' := by
  cases tl
  all_goals by_cases hm : (mode == 4) = true
  all_goals simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.cond_false, Bool.cond_true] at h
  · exact (tradeNettedCore_qoracle qf.pfS qf.pfL (room.mono (by omega)) h).1
  · exact (tradeCore_qoracle qf.pfS qf.pfL (room.mono (by omega)) h).1
  · exact (tradeNettedCore_qoracle qf.pfL qf.pfS (room.mono (by omega)) h).1
  · exact (tradeCore_qoracle qf.pfL qf.pfS (room.mono (by omega)) h).1

private theorem settleMatcherOffersLoop_qoracle {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState} (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8)
    (hMLen : 6 + k.toNat ≤ metas.length) (hAF : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCM : ctxBuf.toNat + 40 ≤ mktArr.toNat) (hMH : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSL : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat) (hSH : s.stackSp.toNat ≤ argsBuf.toNat)
    (hC1 : s.readU64 (ctxBuf + 8) = mktArr) (hC3 : s.readU64 (ctxBuf + 24) = k)
    (hC4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat → s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    ∀ j : Nat, j < k.toNat → QOracle (b.dataPtr (6 + j)) s sEnd := by
  have hB : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases AbstractTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hC3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hC1, hC4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨_, _⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, -, -, -, -, -, -, hs11⟩ := AbstractTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : AbstractTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qf := dataSlots_frame dex market left right (by simp +arith) (by simp) (by simp)
        (by simp +arith) (by simp +arith) (by simp)
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, -⟩ := tradeDispatch_spec _ qf ⟨by omega, by omega⟩ run
      have hQi := tradeDispatch_qoracle _ qf ⟨by omega, by omega⟩ run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSL 3368
      have hTotMem : AbstractTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s corePost
          (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (AbstractTradeWire3.MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
      have hSR (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
        refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hTotMem (by omega) (by omega) fun x hx h => ?_
        obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        have := (b.slot_info nd).1
        simp only [inSpan, UInt64.reduceToNat] at hx
        unfold inSlotFull inSpanNat at hj
        omega
      have hRec := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega)) ((hSR ctxBuf 8 (by omega) (by omega)).trans hC1)
        ((hSR ctxBuf 24 (by omega) (by omega)).trans hC3) ((hSR ctxBuf 32 (by omega) (by omega)).trans hC4)
        dex left right hMkt (fun j _ hj2 => (hSR mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk
      intro j hj1 x hx
      refine (hRec j hj1 x hx).trans ?_
      by_cases hji : j = i.toNat
      · subst hji
        exact (hQi x hx).trans (QOracle.of_stackOnly market.valid (hPreMem16.to_memStackOr (by omega)) x hx)
      · have other := hMkt j hj1
        exact AbstractTradeWire3.cleanSlotData b ((hTotMem.to_memStackOr (by omega)).weaken fun _ =>
          b.inDirtyDataSlots_sub_inDirtySlots) other.nd (by simp +arith [hji]) other.fits
            (rOracle_in_market other.valid hx)
    · exact ((pure_ok_iff _ _ _ _).mp hOk).2 ▸ fun _ _ _ _ => rfl
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    exact ((pure_ok_iff _ _ _ _).mp hOk).2 ▸ fun _ _ _ _ => rfl

/-- Op 23 (`tradeWithMatcher`) preserves all market oracle fields across every settled leg and CPI. -/
theorem keep_tradeWithMatcher (w : TypedWorld) : Keeps w .tradeWithMatcher := by
  intro c c' hStep
  cases hStep with
  | live _ _ metas sg ix hCpi sPost hB hPol _ _ hRun _ =>
    unfold LiveOp.handler at hRun
    obtain ⟨c0, p0⟩ := op23_run_spec hB hPol hRun
    obtain ⟨mktArr, argsBuf, hAF, hCM, hMH, hSL, hSH, hC1, hC3, hC4, hMA, hTail⟩ := p0.hLoopPre
    let b := fullBundle hB w.progId
    have hMLen := c0.hMLen
    have hLoopQ := settleMatcherOffersLoop_qoracle b (i := 0) (k := c0.k8.toUInt64) (s := c0.settlePre)
      (Nat.zero_le _) (UInt64.le_iff_toNat_le.mp c0.hk8) hMLen hAF hCM hMH hSL hSH hC1 hC3 hC4
      c0.dex c0.taker c0.lp c0.mkts (fun j _ => hMA j) hTail
    have allMem := c0.hSettleMemPre.trans_union p0.hLoopStack
    have ac : AccountFrame c (commitTx c metas sg sPost) (fun key => key = b.key ⟨5, by omega⟩ ∨
        ∃ i : Fin metas.length, i.val ∈ (0 :: 1 :: 3 :: (List.range c0.k8.toUInt64.toNat).map (6 + ·)) ∧
          b.key i = key) := accountFrame_of_avoid hB rfl allMem (SlotsAvoid.union
        (SlotsAvoid.of_dirtySlots fun i hi => Or.inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi))))
        (SlotsAvoid.of_dirtyDataSlots fun i hi => Or.inr ⟨i, hi, rfl⟩))
    intro k a b' ha hma _ hb _
    by_cases hInMkt : ∃ j : Nat, ∃ hj : j < c0.k8.toUInt64.toNat, b.key ⟨6 + j, by omega⟩ = k
    · obtain ⟨j, hj, rfl⟩ := hInMkt
      have m := c0.mkts j hj
      have rdJ := (TxCommitFrame.readback_of_header (b := b) (i := ⟨6 + j, by omega⟩) ⟨m.nd, m.wr⟩
        (hdr_unchanged_of_memStackOr_dirtyDataSlots b allMem m.nd fun hi => by
          have h5 : (6 + j : Nat) = 5 := List.mem_singleton.mp hi
          omega)).1
      have hRdPre : mktOf (b.acct ⟨6 + j, by omega⟩) = Market.read b.sPre (b.dataPtr (6 + j)) :=
        (TxBuilderAuto.readStruct b m.nd (svm_codec Market) m.fits).symm
      have hRdPost : mktOf ((commitTx c metas sg sPost).acctOrEmpty (b.key ⟨6 + j, by omega⟩)) =
          Market.read sPost (b.dataPtr (6 + j)) :=
        rdJ.readStruct (svm_codec Market) m.fits
      have haEq : a = b.acct ⟨6 + j, by omega⟩ := (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
      have hPostEq : (commitTx c metas sg sPost).acctOrEmpty (b.key ⟨6 + j, by omega⟩) = b' := by
        simp [Chain.acctOrEmpty, hb]
      rw [haEq, hRdPre, ← hPostEq, hRdPost]
      exact QOracle.toEq m.valid fun x hx => (hLoopQ j hj x hx).trans
        (AbstractTradeWire3.cleanSlotData b c0.hSettleMemPre m.nd (by simp +arith) m.fits
          (rOracle_in_market m.valid hx))
    · have hClean : ¬ (k = b.key ⟨5, by omega⟩ ∨ ∃ i : Fin metas.length,
          i.val ∈ (0 :: 1 :: 3 :: (List.range c0.k8.toUInt64.toNat).map (6 + ·)) ∧ b.key i = k) := by
        rintro (rfl | ⟨i, hi, rfl⟩)
        · exact c0.hProg4Ne (c0.hMcOwnEq.symm.trans ((Option.some.inj (ha.symm.trans c0.hMcSome)) ▸ hma.1))
        · simp only [List.mem_cons] at hi
          rcases hi with h0 | h1 | h3 | hM
          · rw [show i = ⟨0, by omega⟩ from Fin.ext h0] at ha
            exact absurd ((Option.some.inj (ha.symm.trans c0.dex.old) ▸ hma.2.1).symm.trans c0.dex.is.2.1) (by decide)
          · rw [show i = ⟨1, by omega⟩ from Fin.ext h1] at ha
            exact absurd ((Option.some.inj (ha.symm.trans c0.taker.old) ▸ hma.2.1).symm.trans c0.taker.is.2.1)
              (by decide)
          · rw [show i = ⟨3, by omega⟩ from Fin.ext h3] at ha
            exact absurd ((Option.some.inj (ha.symm.trans c0.lp.old) ▸ hma.2.1).symm.trans c0.lp.is.2.1) (by decide)
          · obtain ⟨j, hjR, hjEq⟩ := List.mem_map.mp hM
            exact hInMkt ⟨j, List.mem_range.mp hjR, congrArg b.key (Fin.ext hjEq)⟩
      obtain ⟨b'', hb'', _, hdata, _⟩ := ac.present k a hClean ha
      exact Option.some.inj (hb.symm.trans hb'') ▸ mktEq_of_data_eq hdata

/-- Complete dispatcher-level oracle-field frame (Issue #139) across all 21 live `Core.dispatch` ops. -/
theorem dispatchFrame (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () sPost)
    (hScope : ∀ op : LiveOp, byteArrayRead ix 0 = op.code → w.VaultSeedScope op metas) :
    ∃ op : LiveOp, byteArrayRead ix 0 = op.code ∧
      ((op ≠ .createMarket ∧ op ≠ .updateOracle → Frozen w c (commitTx c metas sg sPost)) ∧
       (op = .updateOracle → ∃ (u : Lifecycle.UpdateOracleAccs.Bundle c metas sg ix w.progId) (a : ChainAcct),
         UpdateOK c sg u.mktKey a)) := by
  obtain ⟨op, hCode, hOp⟩ := routeOK hB hRun
  have hStep : TypedChainStep w (.live op) c (commitTx c metas sg sPost) :=
    .live op c metas sg ix hCpi sPost hB hPol h22 hSig hOp (hScope op hCode)
  refine ⟨op, hCode, fun hNe => ?_, fun hUpd => ?_⟩
  · cases op with
    | initDex => exact keep_initDex w c _ hStep | createMarket => exact absurd rfl hNe.1
    | updateOracle => exact absurd rfl hNe.2 | initPortfolio => exact keep_initPortfolio w c _ hStep
    | depositCollateral => exact keep_depositCollateral w c _ hStep
    | withdrawCollateral => exact keep_withdrawCollateral w c _ hStep
    | depositInsurance => exact keep_depositInsurance w c _ hStep
    | withdrawInsurance => exact keep_withdrawInsurance w c _ hStep
    | depositBuffer => exact keep_depositBuffer w c _ hStep | withdrawBuffer => exact keep_withdrawBuffer w c _ hStep
    | trade => exact keep_trade w c _ hStep | liquidate => exact keep_liquidate w c _ hStep
    | clearDeadLeg => exact keep_clearDeadLeg w c _ hStep | startWindDown => exact keep_startWindDown w c _ hStep
    | resolveMarket => exact keep_resolveMarket w c _ hStep | claimResolved => exact keep_claimResolved w c _ hStep
    | claimReward => exact keep_claimReward w c _ hStep | closeAccount => exact keep_closeAccount w c _ hStep
    | setPortfolioMatcher => exact keep_setPortfolioMatcher w c _ hStep
    | refreshLeg => exact keep_refreshLeg w c _ hStep | tradeWithMatcher => exact keep_tradeWithMatcher w c _ hStep
  · subst hUpd
    exact update hB hOp

end

export AbstractOracleFieldIdK (MarketOracleFieldsEq ROracle QOracle rOracle_in_market rOracle_disj_span clOracle
  NonOracleOff safe_mkt_nonOracle OFrame SfO safeO sweep_oracle_idk sync_oracle_idk debit_oracle_idk credit_oracle_idk
  realize_oracle_idk settle_oracle_idk close_oracle_idk mktEq_of_data_eq Frozen Keeps UpdateOK)
export AbstractOracleFieldSimpleOps (not_mkt_of_pflSize keep_of_simple routeOK update keep_of_postGen
  keep_of_mktPost keep_startWindDown keep_initPortfolio keep_setPortfolioMatcher keep_depositCollateral
  keep_withdrawCollateral keep_depositInsurance keep_withdrawInsurance keep_depositBuffer keep_withdrawBuffer
  keep_claimReward keep_resolveMarket keep_initDex)
export AbstractOracleFieldTrade (findOrAllocLegSlot_oracle_idk freeLegIfEmpty_oracle_idk
  requirePortfolioIm_oracle_idk updatePremiumEwma_oracle_idk creditTradeFee_oracle_idk applyExecSpread_oracle_idk
  bilateralReduceCore_oracle_idk adlActive_oracle_idk mode0Phase_oracle_idk findLegLoop_oracle_idk
  getClockSlot_oracle_idk legCloseCapU64_oracle_idk tradeCore_oracle_idk tradeCore_qoracle
  tradeNettedCore_qoracle keep_trade)
export AbstractOracleFieldDmp (dmp_frozen_of_oracleEq keep_closeAccount keep_claimResolved keep_clearDeadLeg
  keep_refreshLeg)
export AbstractOracleFieldLiq (leg mm equity ValidLiq synced tail settled plain trigger trigger_marginFloor
  mode1Rest_qoracle keep_liquidate)

end Percolator.Verify.AbstractOracleFieldFrameFinal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleFieldFrameFinal."
