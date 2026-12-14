import Percolator.Verify.TypedMarketBookT2Commit1

/-!
# Liquidation Prefix and Settle+Fee Composition (Issue #146)

Extracts the book-relevant prefix state from `handleLiquidate` (`liq_prefix_state_book`)
and composes `settleAndRefreshLeg_book` with `FeeBookStep` into `TwoPflBookRel` (`settle_fee_twoPfl`).
-/

namespace Percolator.Verify.TypedMarketBookT2Prefix

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases TypedKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedLiqMode1 TypedLiqId TypedLiqEnv4 LeanSVM.Verify.AgaveAuto TypedMarketSumsTransport
open TypedMarketSumsT1 TypedMarketSumsT2 TypedChainSums.Transport TypedPoolBucketT2Fee TypedPoolBucketT2
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookKernels1 TypedMarketBookKernels2
open TypedMarketBookKernels3 TypedMarketBookT1Aux TypedMarketBookT2Fee TypedMarketBookTwoPfl

theorem liqRawClose_bounds {shortfall cap lock reqQty rawB : UInt64} (hPos : 0 < rawB.toNat) :
    0 < (liqRawClose shortfall cap lock reqQty rawB).toNat ∧
    (liqRawClose shortfall cap lock reqQty rawB).toNat ≤ rawB.toNat := by
  unfold liqRawClose
  split
  · exact ⟨hPos, Nat.le_refl _⟩
  · rename_i hF
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hF
    have hNe0 : reqQty ≠ 0 := hF.1.2
    have hLt : ¬ rawB.toNat ≤ reqQty.toNat := fun h => hF.2 (UInt64.le_iff_toNat_le.mpr h)
    have hPosR : 0 < reqQty.toNat := Nat.pos_of_ne_zero fun h0 => hNe0 (UInt64.toNat_inj.mp h0)
    exact ⟨hPosR, by omega⟩

theorem liq_prefix_state_book {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState),
      LiqPrefix input s sPost dex mkt victim liqTok mint vault tokProg slice pid mode side n reqQty rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sFresh ∧
      (Market.read s mkt.dataPtr).status ≠ STATUS_RESOLVED ∧
      (Market.read sIn mkt.dataPtr).marketId = mid ∧
      (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).market = readPubkey sIn mkt.keyPtr ∧
      (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).side = side ∧
      (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis = rawB := by
  unfold handleLiquidate at h
  obtain ⟨⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩, hParse, h⟩ :=
    SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.liqUnpack_pure _⟩) h
  obtain ⟨n, hn, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨PureM.numAccounts _⟩) h
  obtain ⟨mode, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.loadOptU8_pure _ _ _⟩) h
  obtain ⟨hMode, h⟩ := bind_require_ok h
  obtain ⟨reqQty, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.loadOptU64_pure _ _ _⟩) h
  obtain ⟨⟨⟩, hDMP, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.checkDMP_pure dex mkt victim pid⟩) h
  iterate 2 obtain ⟨⟨⟩, linked, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨PureM.requireKeyEq _ _ _⟩) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP ‹_› ‹_›
  obtain ⟨⟨⟩, hVM, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.vaultMint_pure _ _ _ _⟩) h
  obtain ⟨⟨⟩, hKN, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨PureM.requireKeyNe _ _ _⟩) h
  obtain ⟨hSt, h⟩ := bind_require_ok (bind_loadU8_ok h)
  have hNotRes : (Market.read s mkt.dataPtr).status ≠ STATUS_RESOLVED := by
    have hAct : (Market.read s mkt.dataPtr).status = STATUS_ACTIVE := beq_iff_eq.mp hSt
    rw [hAct]
    decide
  obtain ⟨curSlot, sIn, hClock, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨cm, cs, cr⟩ := TypedLiqMode1.getClockSlot_stk (hSp.mono (by omega)) hClock
  have hSpIn := cs.room_after (need := 2008) hSp
  obtain ⟨⟨⟩, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.oracleFresh_pure _ _⟩) h
  obtain ⟨mid, hMidR, h⟩ := SvmPeel.bind_pureM_ok h
  have hMidEq : (Market.read sIn mkt.dataPtr).marketId = mid := ((loadU64_ok_iff ..).mp hMidR).1.symm
  obtain ⟨slotIdx, hLoc, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.findLegLoop_pureM _ _ _⟩) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨⟨⟩, hLM, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.legRequireMarket_pure _ _ _⟩) h
  have hMktEq : (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).market = readPubkey sIn mkt.keyPtr :=
    ((Leg.require_market_ok_iff ..).mp hLM).1
  obtain ⟨side, hSideR, h⟩ := SvmPeel.bind_pureM_ok h
  have hSideEq : (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).side = side := ((loadU8_ok_iff ..).mp hSideR).1.symm
  obtain ⟨rawB, hRawR, h⟩ := SvmPeel.bind_pureM_ok h
  have hRawEq : (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis = rawB :=
    ((loadU64_ok_iff ..).mp hRawR).1.symm
  obtain ⟨hOpen, h⟩ := bind_require_ok h
  obtain ⟨-, h⟩ := bind_require_ok (bind_loadU64_ok h)
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  obtain ⟨shortfall, sSettle, hSettle, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hKS, hStS⟩ := TypedLiqMode1.settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have hSpS := hStS.room_after (need := 1952) hSpIn
  unfold PortfolioHeader.get_capital Leg.get_lockedMm Leg.get_cachedMm Leg.get_posPnl at h
  svm_peel_ext_all h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
  let cap := (PortfolioHeader.read sSettle victim.dataPtr).capital
  let leg := Leg.read sSettle (legPtrAt victim.dataPtr slotIdx)
  let close := liqRawClose shortfall cap leg.lockedMm reqQty rawB
  let tail ctx := liqPostFresh dex mkt victim liqTok mint vault tokProg (legPtrAt victim.dataPtr slotIdx) leg.posPnl
    close (rawB - close) cap leg.lockedMm leg.cachedMm shortfall mode side
    (liqTail dex mkt victim tokProg pid n shortfall mode side close curSlot mid ctx slotIdx)
  suffices joined : ∃ ctx u, Stk sSettle u 240 ∧ TypedLiqMeta.MPq sSettle u ∧ tail ctx u = .ok () sPost by
    obtain ⟨ctx, u, total, metadata, rest⟩ := joined
    have steps : StackStep s u 336 := (cs.trans (hStS.trans (k2 := 240) total.2)).mono (by decide)
    obtain ⟨fee, feeIn, feeOut, mathStep, meta', out⟩ :=
      liqPostFresh_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (steps.room_after (hSp.mono (by decide))) rest
    exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, ctx, sIn, sSettle, u,
      ⟨hParse, hn, hDMP, ‹_›, ‹_›, hVM, hKN, of_decide_eq_true hMode,
        hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, ⟨cm, cs⟩, hLoc, hSettle, total, steps,
        (LiqKeeps.of_stk pf ⟨cm, cs⟩).trans (hKS.trans (LiqKeeps.of_stk pf total)), fee, feeIn, feeOut, mathStep,
        (((TypedLiqMeta.MPq.of_pres TypedLiqMeta.mp_clock TypedLiqMeta.pp_clock hClock).trans
          (TypedLiqMeta.MPq.of_pres (TypedLiqMeta.mp_settle _ _ _ _ _ _)
            (TypedLiqMeta.pp_settle _ _ _ _ _ _) hSettle)).trans metadata).trans meta', out⟩,
      hNotRes, hMidEq, hMktEq, hSideEq, hRawEq⟩
  svm_symexec +split h
  all_goals
    change (checkAllLegsFreshLoop victim.dataPtr freshCtx curSlot 0 false >>= fun _ => tail freshCtx) sSettle₈ =
      .ok () sPost at h
    clear_value tail
    obtain ⟨⟨⟩, u, loop, rest⟩ := (bind_ok_iff ..).mp h
    have before : TypedLiqMeta.MPq sSettle sSettle₈ := by
      rw [hsSettle₈, hsSettle₇, hsSettle₆, hsSettle₅, hsSettle₄, hsSettle₃, hsSettle₂, hsSettle₁]
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨_, u, Stk.trans (k1 := 48) (k2 := 192) ⟨by svm_frame_close, hstack⟩
        (checkAllLegsFreshLoop_stack _ _ _ 0 false (hstack.room_after (hSpS.mono (by decide))) loop),
      before.trans (TypedLiqMeta.MPq.of_pres (TypedLiqMeta.mp_cafl _ _ _ _ _ 0 rfl)
        (TypedLiqMeta.pp_cafl _ _ _ _ _ 0 rfl) loop), rest⟩

theorem settle_fee_twoPfl {d m p q i : Ptr} {mk : Pubkey} {sIn sSettle feeIn feeOut : SvmState}
    (hi : i.toNat < 8) (sb : SettleBookRel d m p i sIn sSettle)
    (memM : MemStackOr sSettle feeIn (fun _ => False)) (pf : PFrame d m p)
    (fb : FeeBookStep d m p i feeIn feeOut)
    (hAct : (Leg.read sIn (legPtrAt p i)).active ≠ 0)
    (hSideNe : (Leg.read sIn (legPtrAt p i)).side ≠ SIDE_FLAT)
    (hMkt : (Leg.read sIn (legPtrAt p i)).market = mk)
    (hMid : (Leg.read sIn (legPtrAt p i)).marketId = (Market.read sIn m).marketId)
    (qEq : ∀ k : UInt64, k.toNat < 8 → Leg.read feeOut (legPtrAt q k) = Leg.read sIn (legPtrAt q k)) :
    TwoPflBookRel d m p q mk sIn feeOut := by
  have hD2 := Dex.read_eq_of_memStackOr pf.vd memM (fun _ _ => id)
  have hM2 := Market.read_eq_of_memStackOr pf.vm memM (fun _ _ => id)
  have hL2 (k : UInt64) (hk : k.toNat < 8) := Leg.read_eq_of_memStackOr (pf.leg hk).vl memM (fun _ _ => id)
  have pOth (k : UInt64) (hk : k.toNat < 8) (hne : k ≠ i) :
      Leg.read feeOut (legPtrAt p k) = Leg.read sIn (legPtrAt p k) :=
    (fb.otherLeg k hk hne).trans ((hL2 k hk).trans (sb.otherLeg k hk hne))
  have hS := svmPfl_single_slot (mk := mk) hi pOth
  have hQ := svmPfl_eq_of_legs (mk := mk) qEq
  have hLAct : (Leg.read feeOut (legPtrAt p i)).active = (Leg.read sIn (legPtrAt p i)).active :=
    fb.legAct.trans ((congrArg Leg.active (hL2 i hi)).trans sb.legAct)
  have hLMkt : (Leg.read feeOut (legPtrAt p i)).market = mk :=
    fb.legMkt.trans ((congrArg Leg.market (hL2 i hi)).trans (sb.legMkt.trans hMkt))
  have hLMid : (Leg.read feeOut (legPtrAt p i)).marketId = (Market.read sIn m).marketId :=
    fb.legMid.trans ((congrArg Leg.marketId (hL2 i hi)).trans (sb.legMid.trans hMid))
  have hLSide : (Leg.read feeOut (legPtrAt p i)).side = (Leg.read sIn (legPtrAt p i)).side :=
    fb.legSide.trans ((congrArg Leg.side (hL2 i hi)).trans sb.legSide)
  have hLRaw : (Leg.read feeOut (legPtrAt p i)).rawBasis = (Leg.read sIn (legPtrAt p i)).rawBasis :=
    fb.legRaw.trans ((congrArg Leg.rawBasis (hL2 i hi)).trans sb.legRaw)
  have hLPnl : (Leg.read feeOut (legPtrAt p i)).posPnl = (Leg.read sSettle (legPtrAt p i)).posPnl :=
    fb.legPnl.trans (congrArg Leg.posPnl (hL2 i hi))
  refine ⟨sb.res.trans (by
      unfold ResidualDelta
      rw [fb.res, fb.mkt, hD2, hM2]),
    fb.nextId.trans ((congrArg Dex.nextMarketId hD2).trans sb.nextId),
    (congrArg Market.marketId fb.mkt).trans ((congrArg Market.marketId hM2).trans sb.mid),
    fun hnr => by
      rw [fb.mkt, hM2]
      exact sb.notRes hnr,
    fun wp => svmPflWf_single_slot hi wp pOth (fun hact' => by
      rcases wp.1 i hi (hLAct ▸ hact') with ⟨hO, hR⟩ | ⟨hFl, _⟩
      · exact Or.inl ⟨hLSide.symm ▸ hO, hLRaw.symm ▸ hR⟩
      · exact absurd hFl hSideNe)
      (Or.inr (Or.inl ⟨hAct, hLMid.trans hMid.symm⟩)),
    fun wq => ⟨fun k hk => (qEq k hk).symm ▸ wq.1 k hk, fun a b ha hb => by
      rw [qEq a ha, qEq b hb]
      exact wq.2 a b ha hb⟩,
    fun k hk => if he : k = i then he ▸ Or.inr (Or.inr ⟨hLMkt, hLMid⟩) else Or.inl (pOth k hk he),
    fun k hk => Or.inl (qEq k hk),
    fun mk' hne => by
      have hSo := svmPfl_single_slot (mk := mk') hi pOth
      simp only [slotLong, slotShort, slotActive, slotPosPnl, hMkt, hLMkt, Ne.symm hne,
        and_false, false_and, ↓reduceIte, Nat.add_zero] at hSo
      exact hSo,
    fun mk' _ => svmPfl_eq_of_legs (mk := mk') qEq,
    fun _ _ => by
      have h1 := hS.1
      rw [fb.mkt, hM2, sb.rawL, hQ.1]
      simp only [slotLong, hLAct, hLMkt, hLSide, hLRaw, hMkt] at h1
      omega,
    fun _ _ => by
      have h2 := hS.2.1
      rw [fb.mkt, hM2, sb.rawS, hQ.2.1]
      simp only [slotShort, hLAct, hLMkt, hLSide, hLRaw, hMkt] at h2
      omega,
    fun _ _ => by
      have h3 := hS.2.2.1
      rw [fb.mkt, hM2, sb.actL, hQ.2.2.1]
      simp only [slotActive, hLAct, hLMkt, hLSide, hMkt] at h3
      omega,
    fun _ _ => by
      have h4 := hS.2.2.2
      rw [fb.mkt, hM2, hQ.2.2.2]
      have hP := sb.pnl
      simp only [slotPosPnl, hLAct, hLMkt, hLPnl, hAct, hMkt, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h4
      omega⟩

#print axioms liq_prefix_state_book
#print axioms settle_fee_twoPfl

end Percolator.Verify.TypedMarketBookT2Prefix

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT2Prefix."
