/-
  Issue #161 (Zero-Assumed-Frame Same-Market & Mixed-Market Same-Slot No-Loop Theorem):
  Extends Issue #137 (`AbstractLiqSameMktOtherStep`) to arbitrary finite sequences interleaving BOTH
  other-market AND same-market compiled `handleLiquidate` transactions (mode 1 takeovers and
  mode 0 bankruptcies under `Mode0LegSafe`, classic SPL or Token-2022, zero assumed frames).
  Also proves exact `PErr.positionHealthy` (`116`) error attribution on `liqPostFresh`.
-/
import Percolator.Verify.AbstractLiqSameMktStep
import Percolator.Verify.AbstractLiqSameMktOtherStep
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqPrefix
open Percolator.Verify.TypedLiqPartialRem Percolator.Verify.TypedLiqCrossState
open Percolator.Verify.AbstractLiqSameMktOtherStep
open Percolator.Verify.AbstractLiqSameMktMath Percolator.Verify.AbstractLiqSameMktSafe
open Percolator.Verify.AbstractLiqSameMktStep

namespace Percolator.Verify.AbstractLiqSameMktNoLoop

/-- Exact error-code theorem on compiled `liqPostFresh`: when `shortfall = 0` and
    `legMm ≤ freeCap + legLock + posPnl` (without u64 wrap), `liqPostFresh` fails with
    exact code `PErr.positionHealthy` (`116`). -/
theorem liqPostFresh_err_positionHealthy (dex mkt victim liqTok mint vault tokProg : AccountView)
    (lp : Ptr) (posPnl rawClose remRaw freeCap legLock legMm : UInt64)
    (mode side : UInt8) (tail : SolanaM Unit) (s0 : SvmState)
    (hFit1 : freeCap.toNat + legLock.toNat < 2 ^ 64)
    (hFit2 : freeCap.toNat + legLock.toNat + posPnl.toNat < 2 ^ 64)
    (hHealthy : legMm.toNat ≤ freeCap.toNat + legLock.toNat + posPnl.toNat) :
    liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap
      legLock legMm 0 mode side tail s0 = .err PErr.positionHealthy s0 := by
  unfold liqPostFresh
  have h1 : checkedAdd64 freeCap legLock s0 = .ok (freeCap + legLock) s0 :=
    checkedAdd64_succeeds freeCap legLock s0 hFit1
  have hAdd1 : (freeCap + legLock).toNat = freeCap.toNat + legLock.toNat :=
    MathAuto.toNat_add_eq hFit1
  have h2 : checkedAdd64 (freeCap + legLock) posPnl s0 = .ok (freeCap + legLock + posPnl) s0 :=
    checkedAdd64_succeeds (freeCap + legLock) posPnl s0 (hAdd1.symm ▸ hFit2)
  have hAdd2 : (freeCap + legLock + posPnl).toNat = freeCap.toNat + legLock.toNat + posPnl.toNat := by
    rw [MathAuto.toNat_add_eq (hAdd1.symm ▸ hFit2), hAdd1]
  have hNotLt : ¬ (freeCap + legLock + posPnl < legMm) := by
    rw [UInt64.lt_iff_toNat_lt, hAdd2]
    omega
  have hCond : (decide ((0 : UInt64) > 0) || decide (freeCap + legLock + posPnl < legMm)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
    exact ⟨by decide, hNotLt⟩
  change (checkedAdd64 freeCap legLock >>= fun availCap =>
      checkedAdd64 availCap posPnl >>= fun eq =>
      SolanaM.require ((0 : UInt64) > 0 || eq < legMm) PErr.positionHealthy >>= fun _ => _) s0 = _
  simp only [Bind.bind, SolanaM.bind, h1, h2, SolanaM.require, hCond, Bool.false_eq_true, ↓reduceIte,
    SolanaM.fail]

/-- A single compiled `handleLiquidate` transaction on the SAME market `mktKey`, with
    `victim ≠ pflKey` derived automatically from `TargetLegState` + `hRun`.
    Mode-1 takeovers (`liqIxMode ix = 1`) exclude the target portfolio `pflKey` from acting
    as the voluntary taker (`metas[7]`), while mode-0 bankruptcies require NO `hNotTaker` hypothesis
    and scope `Mode0LegSafe` strictly to the liquidated victim leg (first active leg on `M0.marketId`). -/
structure SameMktLiqStep (pid mktKey pflKey : Pubkey) (L0 : Leg)
    (M0 M1 : Market) (c c' : Chain) : Type where
  metas     : List TxAccMeta
  sg        : List Pubkey
  ix        : ByteArray
  hCpi      : VerifyCpiHandler
  sPost     : SvmState
  hB        : AgaveTxBounds c metas sg ix
  hPol      : CpiPolicyAgave pid hCpi
  hRun      : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost
  hSameMkt  : ∀ (h1 : 1 < metas.length), (metas[1]'h1).key = mktKey
  hNotTaker : liqIxMode ix = 1 → ∀ (h7 : 7 < metas.length), (metas[7]'h7).key ≠ pflKey
  hCommit   : c' = commitTx c metas sg sPost
  hM1       : M1 = mktOf (c'.acctOrEmpty mktKey)
  hMode0Safe : ¬ MarginFieldsEq M0 M1 →
    ∀ (h2 : 2 < metas.length) (j : Nat), j < 8 →
      (legOf (c.acctOrEmpty (metas[2]'h2).key) j).active ≠ 0 →
      (legOf (c.acctOrEmpty (metas[2]'h2).key) j).marketId = M0.marketId →
      (∀ k : Nat, k < j →
        (legOf (c.acctOrEmpty (metas[2]'h2).key) k).active = 0 ∨
        (legOf (c.acctOrEmpty (metas[2]'h2).key) k).marketId ≠ M0.marketId) →
      Mode0LegSafe M0 M1 L0 (legOf (c.acctOrEmpty (metas[2]'h2).key) j).side

/-- Convenience builder for a same-market mode-0 step on the opposite side (no `hNotTaker` needed)
    when the target side is already ADL-reduced (`sideOi < sideRaw`), in wind-down
    (`M1.status = STATUS_WINDDOWN`), or has firewall slack `≥ ⌈L0.rawBasis / 2_000_000⌉`. -/
def SameMktLiqStep.of_opp_safe {pid mktKey pflKey : Pubkey} {L0 : Leg} {M0 M1 : Market}
    {c c' : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost)
    (hSameMkt : ∀ (h1 : 1 < metas.length), (metas[1]'h1).key = mktKey)
    (hMode0 : liqIxMode ix ≠ 1)
    (hCommit : c' = commitTx c metas sg sPost)
    (hM1 : M1 = mktOf (c'.acctOrEmpty mktKey))
    (hOpp : ∀ (h2 : 2 < metas.length) (j : Nat), j < 8 →
      (legOf (c.acctOrEmpty (metas[2]'h2).key) j).active ≠ 0 →
      (legOf (c.acctOrEmpty (metas[2]'h2).key) j).marketId = M0.marketId →
      (∀ k : Nat, k < j →
        (legOf (c.acctOrEmpty (metas[2]'h2).key) k).active = 0 ∨
        (legOf (c.acctOrEmpty (metas[2]'h2).key) k).marketId ≠ M0.marketId) →
      ((legOf (c.acctOrEmpty (metas[2]'h2).key) j).side == SIDE_LONG) ≠ (L0.side == SIDE_LONG))
    (hGuard : M1.status = STATUS_WINDDOWN ∨
      (sideOi L0.side M0).toNat < (sideRaw L0.side M0).toNat ∨
      newMarginNat L0 M0 M0.mmBps + ((L0.rawBasis.toNat - 1) / 2_000_000 + 1) ≤
        L0.lockedMm.toNat + L0.posPnl.toNat) :
    SameMktLiqStep pid mktKey pflKey L0 M0 M1 c c' :=
  ⟨metas, sg, ix, hCpi, sPost, hB, hPol, hRun, hSameMkt, fun h1 => absurd h1 hMode0, hCommit, hM1,
    fun _ h2 j hj hAct hMid hFirst => Or.inl ⟨hOpp h2 j hj hAct hMid hFirst, hGuard⟩⟩

/-- Convenience builder for a same-market liquidation that preserves `MarginFieldsEq` (e.g. ANY
    mode-1 solvent takeover on the same market where `pflKey` is not the voluntary taker `metas[7]`). -/
def SameMktLiqStep.of_margin_fields_eq {pid mktKey pflKey : Pubkey} {L0 : Leg} {M0 M1 : Market}
    {c c' : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost)
    (hSameMkt : ∀ (h1 : 1 < metas.length), (metas[1]'h1).key = mktKey)
    (hNotTaker : liqIxMode ix = 1 → ∀ (h7 : 7 < metas.length), (metas[7]'h7).key ≠ pflKey)
    (hCommit : c' = commitTx c metas sg sPost)
    (hM1 : M1 = mktOf (c'.acctOrEmpty mktKey))
    (hMfe : MarginFieldsEq M0 M1) :
    SameMktLiqStep pid mktKey pflKey L0 M0 M1 c c' :=
  ⟨metas, sg, ix, hCpi, sPost, hB, hPol, hRun, hSameMkt, hNotTaker, hCommit, hM1,
    fun hNe => absurd hMfe hNe⟩

/-- Arbitrary finite sequence (`0, 1, 2, ...` calls) interleaving OTHER-market and SAME-market
    compiled `handleLiquidate` transactions in any order. -/
inductive MixedMktLiqSeq (pid mktKey pflKey : Pubkey) (L0 : Leg) :
    Market → Market → Chain → Chain → Type where
  | nil (M : Market) (c : Chain) : MixedMktLiqSeq pid mktKey pflKey L0 M M c c
  | consOther {M0 M2 : Market} {c0 c1 c2 : Chain} :
      OtherMktLiqStep pid mktKey M0.marketId c0 c1 →
      MixedMktLiqSeq pid mktKey pflKey L0 M0 M2 c1 c2 →
      MixedMktLiqSeq pid mktKey pflKey L0 M0 M2 c0 c2
  | consSame {M0 M1 M2 : Market} {c0 c1 c2 : Chain} :
      SameMktLiqStep pid mktKey pflKey L0 M0 M1 c0 c1 →
      MixedMktLiqSeq pid mktKey pflKey L0 M1 M2 c1 c2 →
      MixedMktLiqSeq pid mktKey pflKey L0 M0 M2 c0 c2

theorem mixedMktLiqSeq_preserves_target {pid mktKey pflKey : Pubkey} {tIdx : Nat}
    {L0 : Leg} {M0 M2 : Market} {c0 c2 : Chain}
    (hNeSpl : pid ≠ splTokenProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (seq : MixedMktLiqSeq pid mktKey pflKey L0 M0 M2 c0 c2)
    (hT : TargetLegState pid mktKey pflKey tIdx M0 L0 c0) :
    TargetLegState pid mktKey pflKey tIdx M2 L0 c2 := by
  induction seq with
  | nil _ _ => exact hT
  | consOther st _ ih =>
    exact ih (st.hCommit ▸ other_market_liq_preserves_target st.hB st.hPol hNeSpl hNe22 st.hRun
      st.hOther hT)
  | consSame st _ ih =>
    have hEqM1 : mktOf ((commitTx _ st.metas st.sg st.sPost).acctOrEmpty mktKey) = _ :=
      (st.hCommit ▸ st.hM1).symm
    have hNext := same_market_liq_preserves_target st.hB st.hPol hNeSpl hNe22 st.hRun
      st.hSameMkt st.hNotTaker (fun hNe h2 j hj hAct hMid hFirst =>
        hEqM1.symm ▸ st.hMode0Safe (hEqM1 ▸ hNe) h2 j hj hAct hMid hFirst) hT
    rw [← st.hCommit, ← st.hM1] at hNext
    exact ih hNext

/-- After ANY successful compiled partial `handleLiquidate` (`rawClose < rawB`) on leg `slotIdx`, the committed
    chain holds `TargetLegState` for that leg.  Shared core of both no-loop headline theorems below. -/
theorem handleLiquidate_partial_targetLegState {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNeSpl : pid ≠ splTokenProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas sg ix pid 7) (slice : LeanSVM.ByteSlice) (mode side : UInt8)
      (reqQty rawB slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState),
      LiqCallBound hCpi b slice mode side reqQty rawB slotIdx curSlot mid shortfall sIn sSettle ∧
      slotIdx.toNat < 8 ∧
      let rc := liqRawClose shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
          (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm reqQty rawB
      (rc.toNat < rawB.toNat →
        let c1 := commitTx c metas sg sPost
        TargetLegState pid (b.key 1) (b.key 2) slotIdx.toNat (mktOf (c1.acctOrEmpty (b.key 1)))
          (legOf (c1.acctOrEmpty (b.key 2)) slotIdx.toNat) c1) := by
  obtain ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
      hBind, hi, hPart⟩ := handleLiquidate_partial_post_healthy hB hPol hNe22 hRun
  have hLen := b.hLen
  obtain ⟨hIsM1, hIsP2⟩ := handleLiquidate_commit_isMkt_isPfl hB hPol hNeSpl hNe22 hRun
    (by omega) (by omega)
  refine ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
    hBind, hi, fun hPartial => ?_⟩
  obtain ⟨_, _, post⟩ := hPart hPartial
  have hRawPos : 0 < (legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2))
      slotIdx.toNat).rawBasis.toNat := by
    rw [post.legEq, post.legRaw, MathAuto.toNat_sub_eq (Nat.le_of_lt post.partialLt)]
    omega
  exact ⟨post.hi, hIsM1, hIsP2, rfl, rfl,
    fun j hj => by
      rw [post.mktEq]
      exact post.firstLeg j hj,
    by
      rw [post.legEq, post.mktEq]
      exact post.legActive,
    by
      rw [post.legEq, post.legSide]
      exact post.openSide,
    hRawPos,
    by
      rw [post.legEq, post.legEntryK, post.legSide, post.mktEq],
    by
      rw [post.legEq, post.mktEq, ← post.mmSynced]
      exact Or.inl post.firewallGe⟩

/-- **Issue #161 Headline (Zero-Assumed-Frame Mixed Cross-Market & Same-Market No-Loop Theorem):**
    After ANY successful compiled partial `handleLiquidate` (`rawClose < rawB`) on leg `slotIdx`,
    followed by ANY finite interleaved sequence of compiled other-market AND same-market
    `handleLiquidate` transactions (`MixedMktLiqSeq`: mode-1 takeovers where `pflKey` is not the
    voluntary taker `metas[7]`, and mode-0 bankruptcies under `Mode0LegSafe` on the liquidated
    victim leg with no `hNotTaker` needed, SPL or Token-2022), ANY retry of compiled
    `handleLiquidate` on `(b.key 1, b.key 2)` MUST return an error. -/
theorem handleLiquidate_partial_after_mixed_mkts_errors {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNeSpl : pid ≠ splTokenProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas sg ix pid 7) (slice : LeanSVM.ByteSlice) (mode side : UInt8)
      (reqQty rawB slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState),
      LiqCallBound hCpi b slice mode side reqQty rawB slotIdx curSlot mid shortfall sIn sSettle ∧
      slotIdx.toNat < 8 ∧
      let rc := liqRawClose shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
          (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm reqQty rawB
      (rc.toNat < rawB.toNat →
        let c1 := commitTx c metas sg sPost
        let M1 := mktOf (c1.acctOrEmpty (b.key 1))
        let L1 := legOf (c1.acctOrEmpty (b.key 2)) slotIdx.toNat
        ∀ {M2 : Market} {c2 : Chain},
          MixedMktLiqSeq pid (b.key 1) (b.key 2) L1 M1 M2 c1 c2 →
        ∀ {metas2 : List TxAccMeta} {sg2 : List Pubkey} {ix2 : ByteArray} {pid2 : Pubkey}
          {hCpi2 : VerifyCpiHandler},
          AgaveTxBounds c2 metas2 sg2 ix2 →
          (∀ (h1 : 1 < metas2.length) (h2 : 2 < metas2.length),
            (metas2[1]'h1).key = b.key 1 ∧ (metas2[2]'h2).key = b.key 2) →
          ∃ (code : UInt64) (st : SvmState),
            handleLiquidate ACC_MEM_LO
              (serializeTxWithCpi c2 metas2 sg2 ix2 pid2 hCpi2) = .err code st) := by
  obtain ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
      hBind, hi, hT⟩ := handleLiquidate_partial_targetLegState hB hPol hNeSpl hNe22 hRun
  exact ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
    hBind, hi, fun hPartial {_ _} seq {_ _ _ _ _} hB2 hKeys2 =>
      targetLegState_errors_retry (mixedMktLiqSeq_preserves_target hNeSpl hNe22 seq (hT hPartial)) hB2 hKeys2⟩

/-- **Issue #137 P2 (Zero-Assumed-Frame Cross-Market No-Loop Theorem):**
    After any successful compiled partial `handleLiquidate` (`rawClose < rawB`) on leg `slotIdx`,
    followed by ANY finite sequence of compiled `handleLiquidate` transactions on other markets
    (same or different portfolio, victim or mode-1 taker, mode 0 or mode 1, SPL or Token-2022),
    any retry of `handleLiquidate` on `(b.key 1, b.key 2)` MUST return an error. -/
theorem handleLiquidate_partial_after_other_markets_errors {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNeSpl : pid ≠ splTokenProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas sg ix pid 7) (slice : LeanSVM.ByteSlice) (mode side : UInt8)
      (reqQty rawB slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState),
      LiqCallBound hCpi b slice mode side reqQty rawB slotIdx curSlot mid shortfall sIn sSettle ∧
      slotIdx.toNat < 8 ∧
      let rc := liqRawClose shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
          (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm reqQty rawB
      (rc.toNat < rawB.toNat →
        let c1 := commitTx c metas sg sPost
        ∀ {c2 : Chain},
          OtherMktLiqSeq pid (b.key 1) (mktOf (c1.acctOrEmpty (b.key 1))).marketId c1 c2 →
        ∀ {metas2 : List TxAccMeta} {sg2 : List Pubkey} {ix2 : ByteArray} {pid2 : Pubkey}
          {hCpi2 : VerifyCpiHandler},
          AgaveTxBounds c2 metas2 sg2 ix2 →
          (∀ (h1 : 1 < metas2.length) (h2 : 2 < metas2.length),
            (metas2[1]'h1).key = b.key 1 ∧ (metas2[2]'h2).key = b.key 2) →
          ∃ (code : UInt64) (st : SvmState),
            handleLiquidate ACC_MEM_LO
              (serializeTxWithCpi c2 metas2 sg2 ix2 pid2 hCpi2) = .err code st) := by
  obtain ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
      hBind, hi, hT⟩ := handleLiquidate_partial_targetLegState hB hPol hNeSpl hNe22 hRun
  exact ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
    hBind, hi, fun hPartial {_} seq {_ _ _ _ _} hB2 hKeys2 =>
      targetLegState_errors_retry (otherMktLiqSeq_preserves_target hNeSpl hNe22 seq (hT hPartial)) hB2 hKeys2⟩

end Percolator.Verify.AbstractLiqSameMktNoLoop

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqSameMktNoLoop."
