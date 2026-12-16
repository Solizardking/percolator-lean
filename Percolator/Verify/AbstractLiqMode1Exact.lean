import Percolator.Verify.AbstractLiqMode1Helpers2
namespace Percolator.Verify.AbstractLiqMode1Exact
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
  Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base
  Percolator.Verify.AbstractCoreExactRules Percolator.Verify.TypedOpenEquityKernels
  Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.AbstractLiqMode1Helpers2
/-- Frame assumption for a mode-1 liquidation: valid disjoint dex, market, victim, and keeper spans. -/
structure Mode1Frame (d m v k : Ptr) : Prop where
  pfV : PFrame d m v
  pfK : PFrame d m k
  disjVK : spansDisjoint v PflOff.size k PflOff.size
/-- Summary of exact mode-1 takeover effects on victim, keeper, and market from `sFee` to `sPost`. -/
structure Mode1RestResult (m v k : Ptr) (side : UInt8) (rawClose : UInt64)
    (sFee sPost : SvmState) (keeperSlot : UInt64) (keeperSettleState : SvmState) : Prop where
  victimPortEq : portfolioEquityState sPost v = portfolioEquityState sFee v
  victimLegEq : ∀ i : UInt64, i.toNat < 8 →
    (Leg.read sPost (legPtrAt v i)).posPnl = (Leg.read sFee (legPtrAt v i)).posPnl
  mktUnchanged : MktTradeFieldsEq (Market.read sPost m) (Market.read sFee m)
  keeperSlotLt : keeperSlot.toNat < 8
  keeperSide : (Leg.read sPost (legPtrAt k keeperSlot)).side = side
  keeperRawGain : (Leg.read sPost (legPtrAt k keeperSlot)).rawBasis.toNat =
    (if (Leg.read sFee (legPtrAt k keeperSlot)).active = 0 then 0
     else (Leg.read sFee (legPtrAt k keeperSlot)).rawBasis.toNat) + rawClose.toNat
  keeperEntryK : ((Leg.read sFee (legPtrAt k keeperSlot)).active = 0 ∨
      (Leg.read sFee (legPtrAt k keeperSlot)).side = SIDE_FLAT ∨ (Leg.read sFee (legPtrAt k keeperSlot)).rawBasis ≠ 0) →
    (Leg.read sPost (legPtrAt k keeperSlot)).entryK =
      if side = SIDE_LONG then (Market.read sFee m).kLong else (Market.read sFee m).kShort
  keeperPostSettlePortEq : portfolioEquityState sPost k = portfolioEquityState keeperSettleState k
  keeperPostSettleLegEq : legEquityState sPost k keeperSlot = legEquityState keeperSettleState k keeperSlot
  keeperEntrySettlePort : ((Leg.read sFee (legPtrAt k keeperSlot)).active = 0 →
      portfolioEquityState sPost k + (Leg.read sFee (legPtrAt k keeperSlot)).posPnl.toNat =
        portfolioEquityState sFee k) ∧
    ((Leg.read sFee (legPtrAt k keeperSlot)).active ≠ 0 →
      MarkSettleEquityRule (Market.read sFee m) (Leg.read sFee (legPtrAt k keeperSlot)) 0
        (portfolioEquityState sFee k) (portfolioEquityState sPost k))
  keeperEntrySettleLeg : ((Leg.read sFee (legPtrAt k keeperSlot)).active = 0 →
      legEquityState sPost k keeperSlot = (PortfolioHeader.read sFee k).capital.toNat) ∧
    ((Leg.read sFee (legPtrAt k keeperSlot)).active ≠ 0 →
      MarkSettleEquityRule (Market.read sFee m) (Leg.read sFee (legPtrAt k keeperSlot)) 0
        (legEquityState sFee k keeperSlot) (legEquityState sPost k keeperSlot))
private theorem pflFoot_disj_other {d m p q : Ptr} (pfP : PFrame d m p) (pfQ : PFrame d m q)
    (disj : spansDisjoint q PflOff.size p PflOff.size) : ∀ x, inSpan q PflOff.size x → ¬ PflFoot d m p x :=
  fun _ hx hf => hf.elim (fun hd => not_inSpan_of_spansDisjoint pfQ.dp hx (inFieldSpans_inSpan pfP.vd (by decide) hd))
    fun h => h.elim (fun hm => not_inSpan_of_spansDisjoint pfQ.mp hx (inFieldSpans_inSpan pfP.vm (by decide) hm))
      fun hp => not_inSpan_of_spansDisjoint disj hp hx
/-- Exact accounting for `mode1Rest`: preserves victim equity and market OI/rawBasis/ADL,
credits `rawClose` to keeper at `entryK = kSide` with exact keeper equity rule. -/
theorem mode1Rest_exact {dex mkt victim keeper : AccountView} {side : UInt8}
    {rawClose curSlot mid freshCtx slotIdx oiSide : UInt64} {sFee sPost : SvmState}
    (fr : Mode1Frame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (AccountView.dataPtr keeper)) (hiV : slotIdx.toNat < 8) (hRoom : StackRoom sFee 600)
    (hRun : mode1Rest dex mkt victim keeper side rawClose curSlot mid freshCtx slotIdx oiSide sFee = .ok () sPost) :
    ∃ (keeperSlot : UInt64) (sKAlloc sKSet : SvmState),
      findOrAllocLegSlot (AccountView.dataPtr keeper) (AccountView.keyPtr mkt) mid sFee = .ok keeperSlot sKAlloc ∧
      settleAndRefreshLeg dex.dataPtr mkt.dataPtr keeper.dataPtr keeperSlot curSlot false sKAlloc = .ok 0 sKSet ∧
      Mode1RestResult mkt.dataPtr victim.dataPtr keeper.dataPtr side rawClose sFee sPost keeperSlot sKSet ∧
      legEquityState sPost victim.dataPtr slotIdx = legEquityState sFee victim.dataPtr slotIdx := by
  let d := AccountView.dataPtr dex
  let m := AccountView.dataPtr mkt
  let v := AccountView.dataPtr victim
  let k := AccountView.dataPtr keeper
  unfold mode1Rest at hRun
  obtain ⟨_, hRun⟩ := bind_require_ok hRun
  obtain ⟨liqSlot, sAlloc, hAlloc, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hiK, hAct, hKHdrA, _, hKMktA, hKMemA, hKSpA, _, hKOthA, hKBranch⟩ :=
    findOrAllocLegSlot_equity fr.pfK hAlloc
  have hAllocFrame : MemStackOr sFee sAlloc (PflFoot d m k) :=
    fun x hx => hKMemA x fun hw => hx (Or.inr (Or.inr (Or.inr hw)))
  obtain ⟨hSideOk, hRun⟩ := bind_require_ok (SvmPeel.bind_loadU8_ok hRun)
  have hSideOr : (Leg.read sAlloc (legPtrAt k liqSlot)).side = SIDE_FLAT ∨
      (Leg.read sAlloc (legPtrAt k liqSlot)).side = side := ((Bool.or_eq_true _ _).mp hSideOk).imp eq_of_beq eq_of_beq
  obtain ⟨kSf, sKSet, hKSet, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hRmAlloc : StackRoom sAlloc 600 := StackRoom.of_sp_eq hRoom hKSpA
  obtain ⟨hKSetPort, hKSetLeg, hKSetAb, hKSetEk, hKSetMkt, hKSetSide, hKSetRaw, hKSetOth⟩ :=
    settleAndRefreshLeg_equity fr.pfK hiK (hRmAlloc.mono (by omega)) hKSet
  obtain rfl : kSf = 0 := Decidable.byContradiction fun hz => Bool.noConfusion (hKSetAb hz)
  have hKSetSp := (settle_keeps fr.pfK hiK curSlot false (hRmAlloc.mono (by omega)) hKSet).2
  have hSF := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m k liqSlot false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctxK, _⟩, _⟩ := settleAndRefreshLeg_spec fr.pfK hiK curSlot false sAlloc
    sKSet 0 rfl rfl rfl rfl (hRmAlloc.mono (by omega)) hSF.1 hSF.2 hKSet
  obtain ⟨_, sKCred, hKCred, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hRmKSet : StackRoom sKSet 544 := hKSetSp.room_after (hRmAlloc.mono (by omega))
  obtain ⟨hCredPort, hCredLeg, hCredRaw, hCredFlat, hCredOpen, hCredMkt, _⟩ :=
    creditLegRaw_equity_and_fields fr.pfK hiK (hRmKSet.mono (by omega)) hKCred
  obtain ⟨_, sIm, hIm, hDebitFree⟩ := (bind_ok_iff ..).mp hRun
  have hRmCred : StackRoom sKCred 504 := (creditLegRaw_stack fr.pfK hiK sKSet sKCred (hRmKSet.mono (by omega))
    hKCred).room_after (hRmKSet.mono (by omega))
  obtain ⟨hImMem, hImSp⟩ := requirePortfolioIm_stack k freshCtx curSlot (hRmCred.mono (by omega)) hIm
  have hVic := equity_eq_of_memStackOr fr.pfV.vp hiV (((hAllocFrame.trans_same
    (.weaken (fun _ => wall_pflFoot fr.pfK hiK) ctxK.w)).trans_same (creditLegRaw_preserves_inv fr.pfK hiK sKSet
    sKCred (hRmKSet.mono (by omega)) hKCred).2.2.2).trans_same (.weaken (fun _ bad => bad.elim) hImMem))
    (pflFoot_disj_other fr.pfK fr.pfV fr.disjVK)
  unfold debitFreeK at hDebitFree
  obtain ⟨_, sDeb, hDeb, hFree⟩ := (bind_ok_iff ..).mp hDebitFree
  have hRmIm : StackRoom sIm 184 := hImSp.room_after (hRmCred.mono (by omega))
  obtain ⟨hDebPort, hDebLeg, _, hDebMkt, hDebOth⟩ := debitLegRaw_equity fr.pfV hiV (hRmIm.mono (by omega)) hDeb
  obtain ⟨hFreePort, hFreeLeg, hFreeHdr, hFreeMkt, hFreeOth⟩ := freeLegIfEmpty_equity fr.pfV hiV hFree
  have hKeep := equity_eq_of_memStackOr fr.pfK.vp hiK (((MemStackOr.weaken (fun _ bad => bad.elim) hImMem).trans_same
    (debitLegRaw_preserves_inv fr.pfV hiV sIm sDeb (hRmIm.mono (by omega)) hDeb).2.2.2).trans_same
    (.weaken (fun x ⟨_, hg, hIn⟩ => by
      obtain rfl := List.mem_singleton.mp hg
      exact .inr (.inr (Specs.legLayout.elemSpan_sub_totalSpan fr.pfV.vp hiV ((legLayout_ptr v slotIdx).symm ▸
        show inSpan (legPtrAt v slotIdx) Leg.size x by simpa [inFieldSpan] using hIn)))
      ) (freeLegIfEmpty_spec fr.pfV slotIdx hiV sDeb sPost hFree).1))
    (pflFoot_disj_other fr.pfV fr.pfK (spansDisjoint_symm fr.disjVK))
  have hMktA : MktTradeFieldsEq (Market.read sKSet m) (Market.read sFee m) := hKMktA ▸ hKSetMkt
  have hKLegPost : Leg.read sPost (legPtrAt k liqSlot) = Leg.read sKCred (legPtrAt k liqSlot) := hKeep.2.1 liqSlot hiK
  have hKSide : (Leg.read sPost (legPtrAt k liqSlot)).side = side := by
    rw [hKLegPost]
    by_cases hFl : (Leg.read sKSet (legPtrAt k liqSlot)).side = SIDE_FLAT
    · exact (hCredFlat hFl).1
    · exact (hCredOpen hFl).1.trans (hKSetSide.trans (hSideOr.resolve_left fun h => hFl (hKSetSide.trans h)))
  have hMktK : (if side = SIDE_LONG then (Market.read sKSet m).kLong else (Market.read sKSet m).kShort) =
      if side = SIDE_LONG then (Market.read sFee m).kLong else (Market.read sFee m).kShort := by
    rw [hMktA.2.2.2.2.2.2.1, hMktA.2.2.2.2.2.2.2.1]
  have hKPostPort : portfolioEquityState sPost k = portfolioEquityState sKSet k := hKeep.2.2.1.trans hCredPort
  have hKPostLeg : legEquityState sPost k liqSlot = legEquityState sKSet k liqSlot := hKeep.2.2.2.trans hCredLeg
  have hVPnlAll : ∀ i : UInt64, i.toNat < 8 →
      (Leg.read sPost (legPtrAt v i)).posPnl = (Leg.read sFee (legPtrAt v i)).posPnl := by
    intro i hi
    by_cases hEqI : i = slotIdx
    · subst hEqI
      have hS1 := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hiV hDebOth
      have hS2 := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hiV hFreeOth
      have hCapEq := AbstractPortfolioSumsT2.rawLeg_credit (side := none) fr.pfV hiV (hRmIm.mono (by omega)) hDeb
      unfold portfolioEquityState at hDebPort hFreePort
      rw [hFreeHdr] at hFreePort
      refine (UInt64.toNat_inj.mp ?_).trans (congrArg Leg.posPnl (hVic.2.1 i hi))
      dsimp only [v] at hS1 hS2 ⊢
      omega
    · exact congrArg Leg.posPnl (((hFreeOth i hi hEqI).trans (hDebOth i hi hEqI)).trans (hVic.2.1 i hi))
  refine ⟨liqSlot, sAlloc, sKSet, hAlloc, hKSet, ?_, hFreeLeg.trans (hDebLeg.trans hVic.2.2.2)⟩
  have mk := @Mode1RestResult.mk mkt.dataPtr victim.dataPtr keeper.dataPtr side rawClose sFee sPost liqSlot sKSet
    (hFreePort.trans (hDebPort.trans hVic.2.2.1)) hVPnlAll ((hFreeMkt ▸ hDebMkt).trans
    (Market.read_eq_of_memStackOr fr.pfK.vm hImMem (fun _ _ bad => bad) ▸ hCredMkt.trans hMktA)) hiK hKSide
  rcases hKBranch with ⟨rfl, _⟩ | ⟨hA0, hFl, hR0, hP0, hL0⟩
  · refine mk ?_ (fun hValid => ?_) hKPostPort hKPostLeg ⟨fun h => absurd h hAct, fun _ => hKPostPort ▸ hKSetPort⟩
      ⟨fun h => absurd h hAct, fun _ => hKPostLeg ▸ hKSetLeg⟩
    · rw [hKLegPost, hCredRaw, hKSetRaw, ite_eq_right hAct]
    · rw [hKLegPost]
      by_cases hFl : (Leg.read sAlloc (legPtrAt k liqSlot)).side = SIDE_FLAT
      · exact (hCredFlat (hKSetSide.trans hFl)).2.trans hMktK
      · rw [(hCredOpen (hKSetSide ▸ hFl)).2, hKSetEk hFl ((hValid.resolve_left hAct).resolve_left hFl),
          hSideOr.resolve_left hFl]
  · refine mk ?_ (fun _ => (congrArg Leg.entryK hKLegPost).trans ((hCredFlat (hKSetSide.trans hFl)).2.trans hMktK))
      hKPostPort hKPostLeg ⟨fun _ => ?_, fun h => (h hA0).elim⟩ ⟨fun _ => ?_, fun h => (h hA0).elim⟩
    · rw [hKLegPost, hCredRaw, hKSetRaw, ite_eq_left hA0, hR0, UInt64.toNat_zero]
    · simp only [MarkSettleEquityRule, hFl, true_or, ↓reduceIte] at hKSetPort
      have hSumA := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hiK hKOthA
      rw [hP0, UInt64.toNat_zero] at hSumA
      rw [hKPostPort, hKSetPort, portfolioEquityState, portfolioEquityState, hKHdrA]
      omega
    · simp only [MarkSettleEquityRule, hFl, true_or, ↓reduceIte] at hKSetLeg
      rw [hKPostLeg, hKSetLeg, legEquityState, hKHdrA, hP0, hL0]
      simp
end Percolator.Verify.AbstractLiqMode1Exact
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1Exact."
