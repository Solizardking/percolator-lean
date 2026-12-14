/-
  Issue #161 (Zero-Assumed-Frame Single-Step Same-Market Preservation):
  Proves that ANY successful compiled `handleLiquidate` targeting the SAME market `mktKey`
  (mode 0 or mode 1, classic SPL or Token-2022) preserves `TargetLegState` for the updated
  market `M' = mktOf ((commitTx c metas sg sPost).acctOrEmpty mktKey)`:
  - `victim ≠ pflKey` is DERIVED automatically from `targetLegState_errors_retry` + `hRun`.
  - Mode 1 (solvent takeover): preserves `MarginFieldsEq M0 M'` and `TargetLegState` with
    zero market-side assumptions (as long as `pflKey` is not the voluntary taker `metas[7]`).
  - Mode 0 (bankruptcy): requires NO `hNotTaker` hypothesis and preserves `TargetLegState` whenever
    `Mode0LegSafe M0 M' L0 vSide` holds on the liquidated victim leg (covering opposite-side
    wind-down, opposite-side already-reduced `oi < raw`, opposite-side cushion-slack, same-side
    active ADL, and ALL same-side wind-down cases including `0 < oi < raw`).
-/
import Percolator.Verify.TypedLiqSameMktSafe
import Percolator.Verify.TypedLiqCrossStep
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
open Percolator.Verify.TypedLiqFeeCpi Percolator.Verify.TypedLiqPrefix
open Percolator.Verify.TypedLiqNoLoop Percolator.Verify.TypedLiqFeeStep
open Percolator.Verify.TypedLiqCommitFrame Percolator.Verify.TypedLiqCrossHelpers
open Percolator.Verify.TypedLiqCrossState Percolator.Verify.TypedLiqTailPost
open Percolator.Verify.TypedLiqSameMktMath Percolator.Verify.TypedLiqSameMktWd
open Percolator.Verify.TypedLiqSameMktMode0 Percolator.Verify.TypedLiqSameMktSafe

namespace Percolator.Verify.TypedLiqSameMktStep

private theorem same_mkt_tail_preserve {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid mktKey pflKey : Pubkey} {hCpi : VerifyCpiHandler}
    {tIdx : Nat} {M0 : Market} {L0 : Leg}
    (b : TxSlotBundle c metas sg ix pid 7) (accounts : DMPCtx c metas sg ix pid)
    (hnd : ∀ i, b.nonDup i = true) (hNeSpl : pid ≠ splTokenProgId)
    {slotIdx freeCap legLock liqFee : UInt64} {sFeeIn sFee sPost : SvmState} {ex : List Nat}
    (feeOut : LiqFeeOut b hCpi slotIdx freeCap legLock liqFee sFeeIn sFee)
    (tailFoot : MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ ex)))
    (hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
      (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat))
    (hKey1 : b.key 1 = mktKey) (hKey2Ne : b.key 2 ≠ pflKey)
    (hExNe : ∀ i (hi' : i < metas.length), i ∈ ex → (metas[i]'hi').key ≠ pflKey)
    (hMagM : (Market.read sPost (b.dataPtr 1)).magic = MAGIC_MARKET)
    (hMagP : (PortfolioHeader.read sPost (b.dataPtr 2)).magic = MAGIC_PORTFOLIO)
    (hT : TargetLegState pid mktKey pflKey tIdx M0 L0 c)
    (hCore : MarginCoreEq M0 (Market.read sPost (b.dataPtr 1)))
    (hFire : newMarginNat L0 (Market.read sPost (b.dataPtr 1))
      (Market.read sPost (b.dataPtr 1)).mmBps ≤ L0.lockedMm.toNat + L0.posPnl.toNat ∨
      (Market.read sPost (b.dataPtr 1)).status = STATUS_WINDDOWN) :
    TargetLegState pid mktKey pflKey tIdx
      (mktOf ((commitTx c metas sg sPost).acctOrEmpty mktKey)) L0 (commitTx c metas sg sPost) := by
  obtain ⟨hIsM1, _⟩ := commit_readback_isMkt_isPfl b accounts hnd hAllMem hMagM hMagP
  obtain ⟨hMktRd, _, _⟩ := commit_readback_mkt_pfl b accounts hnd hAllMem
  obtain ⟨aP, hOldP, hIsP⟩ := hT.pflEx
  have hCleanP : ∀ i (hi' : i < metas.length), i ∈ [0, 1, 2] ++ ex → (metas[i]'hi').key ≠ pflKey := by
    intro i hi' hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (rfl | rfl | rfl) | hInEx
    · exact key_ne_of_size_ne accounts.hD hOldP accounts.szD hIsP.2.1 (by decide)
    · exact key_ne_of_size_ne accounts.hM hOldP accounts.szM hIsP.2.1 (by decide)
    · exact hKey2Ne
    · exact hExNe i hi' hInEx
  obtain ⟨aP', hNewP, hOwnP, hDataP, _⟩ :=
    commit_preserves_prog_acct b hNeSpl feeOut tailFoot hAllMem hOldP hIsP.1 hCleanP
  obtain ⟨hPflEx', hLegsEq'⟩ := preserve_pfl_of_commit hOldP hIsP hNewP hOwnP hDataP
  have hMPostEq : mktOf ((commitTx c metas sg sPost).acctOrEmpty mktKey) =
      Market.read sPost (b.dataPtr 1) := by
    rw [← hKey1]
    exact hMktRd
  refine ⟨hT.ht8, hKey1 ▸ hIsM1, hPflEx', rfl, (hLegsEq' tIdx).trans hT.legEq, fun j hj => ?_, ?_,
    hT.openSide, hT.rawPos, ?_, ?_⟩
  · rw [hLegsEq' j, hMPostEq, hCore.marketId]
    exact hT.firstLeg j hj
  · rw [hMPostEq, hCore.marketId]
    exact hT.active
  · rw [hMPostEq, hCore.sideK_eq L0.side]
    exact hT.settled
  · rw [hMPostEq]
    exact hFire

/-- **Zero-assumed-frame single-step same-market preservation:**
    Any successful compiled `handleLiquidate` on the SAME market `mktKey` (mode 0 or mode 1,
    SPL or Token-2022) preserves `TargetLegState` for the updated market `M'`:
    - `victim ≠ pflKey` is DERIVED automatically (contradiction via `targetLegState_errors_retry`).
    - Mode 1 needs ONLY `hNotTaker` (no market-side condition at all, since `MarginFieldsEq M0 M'`).
    - Mode 0 needs NO `hNotTaker` and uses `hMode0Safe` on the liquidated victim leg whenever
      `¬ MarginFieldsEq M0 M'`. -/
theorem same_market_liq_preserves_target {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNeSpl : pid ≠ splTokenProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost)
    {mktKey pflKey : Pubkey} {tIdx : Nat} {M0 : Market} {L0 : Leg}
    (hSameMkt : ∀ (h1 : 1 < metas.length), (metas[1]'h1).key = mktKey)
    (hNotTaker : liqIxMode ix = 1 → ∀ (h7 : 7 < metas.length), (metas[7]'h7).key ≠ pflKey)
    (hMode0Safe :
      let M' := mktOf ((commitTx c metas sg sPost).acctOrEmpty mktKey)
      ¬ MarginFieldsEq M0 M' →
      ∀ (h2 : 2 < metas.length) (j : Nat), j < 8 →
        (legOf (c.acctOrEmpty (metas[2]'h2).key) j).active ≠ 0 →
        (legOf (c.acctOrEmpty (metas[2]'h2).key) j).marketId = M0.marketId →
        (∀ k : Nat, k < j →
          (legOf (c.acctOrEmpty (metas[2]'h2).key) k).active = 0 ∨
          (legOf (c.acctOrEmpty (metas[2]'h2).key) k).marketId ≠ M0.marketId) →
        Mode0LegSafe M0 M' L0 (legOf (c.acctOrEmpty (metas[2]'h2).key) j).side)
    (hT : TargetLegState pid mktKey pflKey tIdx M0 L0 c) :
    TargetLegState pid mktKey pflKey tIdx
      (mktOf ((commitTx c metas sg sPost).acctOrEmpty mktKey)) L0 (commitTx c metas sg sPost) := by
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi
    (k := 2048) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, mode, side, n, _, _, slotIdx, curSlot, mid, _, _,
      sIn, sSettle, sFresh, hU, hN, hModeLoad, _, hDMP, hMD, hPD, hVM, _, hi, _, _, _, _, hIn,
      hMid, hLoc, hSideIn, _, hSettle, hFr, hStAll, hMPFr, hPostFresh⟩ :=
    handleLiquidate_to_postFresh hSp0 (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have hLen := b.hLen
  have hKey1 : b.key 1 = mktKey := hSameMkt (by omega)
  have hFire0 : newMarginNat L0 M0 M0.mmBps ≤ L0.lockedMm.toNat + L0.posPnl.toNat := by
    rcases hT.firewall with hFire | hWd
    · exact hFire
    · have hAct := handleLiquidate_status_active hB hRun (fun _ => hSameMkt (by omega))
      rw [hT.mktEq, hWd] at hAct
      exact absurd hAct (by decide)
  have hKey2Ne : b.key 2 ≠ pflKey := fun hEq => by
    obtain ⟨code, st, hErr⟩ := targetLegState_errors_retry hT hB (pid2 := pid) (hCpi2 := hCpi)
      (fun h1 h2 => ⟨hSameMkt h1, hEq⟩)
    rw [hRun] at hErr
    cases hErr
  have hSpIn : StackRoom sIn 128 :=
    StackStep.room_after (need := 128) (k := 40) (hSp0.mono (by decide)) hIn.2
  have hSpFr : StackRoom sFresh 64 :=
    StackStep.room_after (k := 336) (hSp0.mono (by decide)) hStAll
  obtain ⟨hMPre, hPPre, hLPre⟩ := pre_readback_dmp_call b accounts hnd
  have hMIn : Market.read sIn (b.dataPtr 1) = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ hx => hx)
  obtain ⟨hHIn, hLIn⟩ := pfl_read_frame pf hIn.1 (fun _ _ hx => hx)
  have hM0Eq : Market.read sIn (b.dataPtr 1) = M0 := by
    have h1 : Market.read (b.sPreCpi hCpi) (b.dataPtr 1) = mktOf (c.acctOrEmpty mktKey) := by
      rw [hMPre]
      exact congrArg (fun k => mktOf (c.acctOrEmpty k)) hKey1
    exact hMIn.trans (h1.trans hT.mktEq)
  have hMidEq : mid = M0.marketId := by
    have h1 := ((Market.get_marketId_ok_iff ..).mp hMid).1
    dsimp only [TxSlotBundle.dataPtr] at hM0Eq
    rw [hM0Eq] at h1
    exact h1
  have hLocSpec := (findLegLoop_spec (h := hLoc)).2.elim id fun h0 => absurd (h0.1 ▸ hi) (by decide)
  have hA : (Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0 := hLocSpec.2.2.1.1
  have hLocMid : (Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx)).marketId = M0.marketId :=
    hLocSpec.2.2.1.2.trans hMidEq
  have hLegInEq : Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx) =
      legOf (c.acctOrEmpty (metas[2]'(by omega)).key) slotIdx.toNat := by
    have h1 := hLIn slotIdx hi
    have h2 := hLPre slotIdx.toNat hi
    rw [UInt64.ofNat_toNat] at h2
    exact h1.trans h2
  have hSideEq : side = (legOf (c.acctOrEmpty (metas[2]'(by omega)).key) slotIdx.toNat).side :=
    ((Leg.get_side_ok_iff ..).mp hSideIn).1.trans (congrArg Leg.side hLegInEq)
  have hSetId := (settleAndRefreshLeg_id pf hi (hSpIn.mono (by decide)) hSettle).1
  have hMfeSet : MarginFieldsEq M0 (Market.read sSettle (b.dataPtr 1)) :=
    hM0Eq ▸ (settleAndRefreshLeg_margin_and_settled pf hi (hSpIn.mono (by decide)) hSettle).1
  obtain ⟨_, liqFee, _, sFeeIn, sFee, _, _, hLeAvail, hStFee, hMPFee, hFeeBlk, hTail⟩ :=
    liqPostFresh_any_fee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSpFr pf.vm hPostFresh
  have hMemFrFee : MemStackOr sSettle sFeeIn (fun _ => False) :=
    MemStackOr.trans_same hFr.1 hStFee.2.1
  have hMFeeIn : Market.read sFeeIn (b.dataPtr 1) = Market.read sSettle (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm hMemFrFee (fun _ _ hx => hx)
  obtain ⟨hHdrFeeIn, hLegFeeIn⟩ := pfl_read_frame pf hMemFrFee (fun _ _ hx => hx)
  obtain ⟨c2, _, _⟩ := o13_settle_cert pf hi (hSpIn.mono (by decide)) hA hSettle
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMemFrFee)
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  have roomFeeIn : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by decide)) (hStAll.trans hStFee.1)
  have feeOut := liqFeeBlock_dmp_preserve b accounts pf hnd hPol hNe22 hVM hi
    (congrArg PortfolioHeader.capital hHdrFeeIn)
    (congrArg Leg.lockedMm (hLegFeeIn slotIdx hi)) hLeAvail prefixFrame
    (hMPFr.trans hMPFee) roomFeeIn hFeeBlk
  have hMfeFee : MarginFieldsEq M0 (Market.read sFee (b.dataPtr 1)) := by
    have h1 := feeOut.mktEq
    dsimp only [TxSlotBundle.dataPtr] at h1 hMFeeIn ⊢
    rw [h1, hMFeeIn]
    exact hMfeSet
  have hMktMagFee : (Market.read sFee (b.dataPtr 1)).magic = MAGIC_MARKET := by
    have h1 := hSetId.2.1
    have hFeeM := feeOut.mktEq
    dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.sPreCpi] at hFeeM hMIn hMPre hMFeeIn ⊢
    rw [hFeeM, hMFeeIn, h1, hMIn, hMPre]
    change (mktOf (c.acctOrEmpty (accounts.b.key 1))).magic = MAGIC_MARKET
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup accounts.hM]
    exact accounts.magM
  have hPflMagFee : (PortfolioHeader.read sFee (b.dataPtr 2)).magic = MAGIC_PORTFOLIO := by
    have h1 := hSetId.2.2.2.1
    have hFeeH := feeOut.hdrMag
    dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.sPreCpi] at hFeeH hHIn hPPre hHdrFeeIn ⊢
    rw [hFeeH, congrArg PortfolioHeader.magic hHdrFeeIn, h1,
      congrArg PortfolioHeader.magic hHIn, hPPre]
    change (pflOf (c.acctOrEmpty (accounts.b.key 2))).magic = MAGIC_PORTFOLIO
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup accounts.hP]
    exact accounts.magP
  have victimDirt {ex : List Nat} {x : Ptr}
      (hx : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
      DirtyData b ([0, 1, 2] ++ ex) x :=
    let ⟨j, hj, mem, nj, lo, hi'⟩ := dirty_lift (pflFoot_inDirty b hnd accounts hx)
    ⟨j, hj, List.mem_append_left ex mem, nj, lo, hi'⟩
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ :=
      liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have hds53 : ∀ j ∈ ([5, 3] : List Nat), j = 3 ∨ j = 5 := fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    have agree6 := agree6_of_feeFoot hnd hds53 feeOut.feeFoot
    have feeHdr0 : AccMemUnchanged (b.sPreCpi hCpi) sFee (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean feeOut.feeFoot (by omega) (b.hNonDup 0 (hnd 0)) (by decide) (Or.inr rfl)
        (Nat.le_add_right 88 _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := TypedLiqEnv4.takeover_accounts b.hB hCpi b hnd agree6
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr0).1 hN hn9 pf
      (size_le accounts.hD accounts.szD) (size_le accounts.hM accounts.szM)
      (size_le accounts.hP accounts.szP) hlq hG
    have hU2 := (TypedLiqId.mode1_rest pf hi ts.frame feeOut.roomFee rest).1
    have hMfePost : MarginFieldsEq M0 (Market.read sPost (b.dataPtr 1)) :=
      hMfeFee.trans (mode1Rest_mfe pf hi ts.frame feeOut.roomFee rest)
    obtain ⟨_, eQ, typedQ, _, _⟩ := ts.account
    have hz7 : (c.acctOrEmpty (metas[7]'(Nat.lt_of_lt_of_le (by decide) b8.hLen)).key).data.size =
        PflOff.size.toNat :=
      AgaveAuto.acctOrEmpty_eq_of_lookup eQ ▸ (portfolioLayout_totalSize ▸ typedQ.2.1)
    have tailFoot : MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ [7])) :=
      hU2.2.2.2.weaken fun x hx => hx.elim victimDirt fun h => h.elim (victimDirt ∘ Or.inl) fun h =>
        h.elim (victimDirt ∘ Or.inr ∘ Or.inl) (span7_dirty b8 ts.canonical hz7)
    have hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
        (fun x => (DirtyData b ([0, 1, 2] ++ [7]) x ∨ b.inDirtySlots [5, 3] x) ∨
          x.toNat < ACC_MEM_LO.toNat) :=
      (feeOut.feeFoot.trans tailFoot).weaken fun _ h => h.elim
        (Or.imp_left (Or.imp_left fun ⟨j, hj, m, nj, s1, s2⟩ =>
          ⟨j, hj, List.mem_append_left [7] m, nj, s1, s2⟩)) (Or.inl ∘ Or.inl)
    exact same_mkt_tail_preserve b accounts hnd hNeSpl feeOut tailFoot hAllMem hKey1 hKey2Ne
      (fun i hi' hIn7 => by
        rcases List.mem_singleton.mp hIn7 with rfl
        exact hNotTaker (liq_mode_eq_ix hB hU hModeLoad).symm hi')
      (hU2.1.2.1.trans hMktMagFee) (hU2.1.2.2.2.1.trans hPflMagFee) hT (MarginFieldsEq.toCore hMfePost)
      (Or.inl ((hMfePost.newMarginNat_eq L0).symm ▸ hFire0))
  · rw [liqTail_mode0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm1] at hTail
    obtain ⟨hId0, _, hFoot0, _, _⟩ :=
      TypedLiqId.mode0_id_frame_gsum pf hi _ _ curSlot (feeOut.roomFee.mono (by decide)) hTail
    have hDelta := mode0Phase_mkt_delta pf hi _ _ curSlot (feeOut.roomFee.mono (by decide)) hTail
    have tailFoot : MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ [])) :=
      hFoot0.weaken fun _ => victimDirt
    have hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
        (fun x => (DirtyData b ([0, 1, 2] ++ []) x ∨ b.inDirtySlots [5, 3] x) ∨
          x.toNat < ACC_MEM_LO.toNat) :=
      (feeOut.feeFoot.trans tailFoot).weaken fun _ h => h.elim
        (Or.imp_left (Or.imp_left fun ⟨j, hj, m, nj, s1, s2⟩ =>
          ⟨j, hj, List.mem_append_left [] m, nj, s1, s2⟩)) (Or.inl ∘ Or.inl)
    obtain ⟨hMktRd, _, _⟩ := commit_readback_mkt_pfl b accounts hnd hAllMem
    have hMPostEq : mktOf ((commitTx c metas sg sPost).acctOrEmpty mktKey) =
        Market.read sPost (b.dataPtr 1) := hKey1 ▸ hMktRd
    have hCoreFire : MarginCoreEq M0 (Market.read sPost (b.dataPtr 1)) ∧
        (newMarginNat L0 (Market.read sPost (b.dataPtr 1))
          (Market.read sPost (b.dataPtr 1)).mmBps ≤ L0.lockedMm.toNat + L0.posPnl.toNat ∨
          (Market.read sPost (b.dataPtr 1)).status = STATUS_WINDDOWN) := by
      by_cases hMfe : MarginFieldsEq M0 (Market.read sPost (b.dataPtr 1))
      · exact ⟨MarginFieldsEq.toCore hMfe, Or.inl ((hMfe.newMarginNat_eq L0).symm ▸ hFire0)⟩
      · have hFirst : ∀ k : Nat, k < slotIdx.toNat →
            (legOf (c.acctOrEmpty (metas[2]'(by omega)).key) k).active = 0 ∨
            (legOf (c.acctOrEmpty (metas[2]'(by omega)).key) k).marketId ≠ M0.marketId := fun k hk => by
          have hk8 : k < 8 := Nat.lt_trans hk hi
          have hku : (UInt64.ofNat k).toNat < 8 := Specs.ofNat_lt8 hk8
          have hkLt : UInt64.ofNat k < slotIdx := UInt64.lt_iff_toNat_lt.mpr (by
            rw [ofNat_toNat' hk8]
            exact hk)
          have hNo := hLocSpec.2.2.2 (UInt64.ofNat k) (Nat.zero_le _) hkLt
          have hEqK : Leg.read sIn (legPtrAt (b.dataPtr 2) (UInt64.ofNat k)) =
              legOf (c.acctOrEmpty (metas[2]'(by omega)).key) k := (hLIn _ hku).trans (hLPre k hk8)
          by_cases hka : (legOf (c.acctOrEmpty (metas[2]'(by omega)).key) k).active = 0
          · exact Or.inl hka
          · exact Or.inr fun hkm => hNo ⟨hEqK.symm ▸ hka, (hEqK.symm ▸ hkm).trans hMidEq.symm⟩
        have hSafe := hMode0Safe (hMPostEq.symm ▸ hMfe) (by omega) slotIdx.toNat hi
          (hLegInEq ▸ hA) (hLegInEq ▸ hLocMid) hFirst
        rw [hMPostEq, ← hSideEq] at hSafe
        exact mode0Delta_preserves_firewall hMfeFee hDelta hT.openSide hT.rawPos hFire0 hSafe
    exact same_mkt_tail_preserve b accounts hnd hNeSpl feeOut tailFoot hAllMem hKey1 hKey2Ne
      (fun _ _ h => absurd h (List.not_mem_nil))
      (hId0.2.1.trans hMktMagFee) (hId0.2.2.2.1.trans hPflMagFee) hT hCoreFire.1 hCoreFire.2

end Percolator.Verify.TypedLiqSameMktStep

#print axioms Percolator.Verify.TypedLiqSameMktStep.same_market_liq_preserves_target
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktStep."
