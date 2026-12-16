import Percolator.Verify.TypedOp23LpGrowPreHyps

/-!
Constructs `LpGrowCoreHyps 1040` at the post-CPI Core entry state `tail.sCore` from pre-CPI
`LpGrowMatcherPreCoreHyps`, real `sysInvokeSignedC` writeback, `matcherBackSetup`, and
`matcherOfferWrite` — covering Case A (LP open from flat/unallocated) and Case B (LP grow same side),
both taker directions (`takerIsLong = 0` close-Long and `takerIsLong ≠ 0` close-Short), post-ADL
markets, and arbitrary unsettled PnL, with Astra-safe stack bound `t.stackSp.toNat ≤ freshCtx.toNat`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowBridge
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyCoreHelpers

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.CPI
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1ExistsA (hdr_pfl)
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowMatcher
open Percolator.Verify.TypedOp23LpGrowPreHyps

/-- Transport pre-CPI `LpGrowMatcherPreCoreHyps` across real `sysInvokeSignedC`, `matcherBackSetup`,
    and `matcherOfferWrite` to build `LpGrowCoreHyps 1040` at `tail.sCore`. -/
theorem build_lpGrowCoreHyps_postCpi {kind : LpStartKind} {sM sQuote tM sC : SvmState}
    {f : MatcherFront} (q : AdlLpGrowMatcher sQuote) (mCore : Ptr) (market : AccountView)
    (freshCtx : Ptr)
    (callbackFrame : MemStackOr sM tM (inSpan q.ctx AmmOff.size))
    (call : sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, tM.mem))
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (arrayWindow : ∀ x : Ptr,
      f.mktArr.toNat ≤ x.toNat → x.toNat < f.mktArr.toNat + f.k.toNat * 8 →
      cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) x
        (cpiModeOf sM (matcherInvocation sM f.wire)) = false)
    (pre : LpGrowMatcherPreCoreHyps kind f.dData mCore f.takerData f.lpData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice q.takerIsLong f sM)
    (mark : pre.M.markPrice = q.mark) (im : pre.M.imBps = q.imBps) (mm : pre.M.mmBps = q.mmBps)
    (stackRoom : StackRoom sM 80) (freshPtr : freshCtx = sM.stackSp - 40)
    (tail : LpGrowTailReady 1040 f sC
      (tM.readU64 (q.ctx + AmmOff.quotesBase)) (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))))
    (offerMarket : tail.offer.mkt = market) (dataMarket : AccountView.dataPtr tail.offer.mkt = mCore)
    (range : LpGrowQuoteRange pre.M q.maxQty q.limitPrice
      (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))) (tM.readU64 (q.ctx + AmmOff.quotesBase))
      q.takerIsLong) :
    let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
    let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
    ∃ H : LpGrowCoreHyps 1040 kind (lpGrowHoMode q.takerIsLong) f.dData mCore
        f.takerData f.lpData tail.offer.argsBuf tail.sCore,
      H.D = pre.D ∧ H.M = pre.M ∧ H.HSell = pre.HSell ∧ H.HBuy = pre.HBuy ∧
      H.LSell = pre.LSell ∧ H.LBuy = pre.LBuy ∧ H.slotSell = pre.slotSell ∧
      H.slotBuy = pre.slotBuy ∧ H.mktKey = AccountView.keyPtr market ∧
      H.qty = fq ∧ H.execPrice = px ∧ tail.sCore.slot = sM.slot ∧
      readPubkey tail.sCore (AccountView.keyPtr market) =
        readPubkey sM (AccountView.keyPtr market) := by
  let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
  let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
  obtain ⟨_, _, _, proposal, callback, spC, _, _, slotC, writeback, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ sM sC syscall
  change sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, proposal) at callback
  have proposalEq := (Prod.mk.inj (callback.symm.trans call)).2
  subst proposal
  have cpiFrame : MemStackOr sM sC (inSpan q.ctx AmmOff.size) := by
    intro x hx
    rw [writeback]
    split
    · exact callbackFrame x hx
    · rfl
  obtain ⟨writeBelow, spWrite, slotWrite, rdMk, _, _, rdQty, rdPx, rdFresh⟩ :=
    matcherOfferWrite_facts_general tail.argsBound (spC ▸ stackRoom.2) tail.write
  have cRoom : StackRoom sC 80 := ⟨spC ▸ stackRoom.1, spC ▸ stackRoom.2⟩
  have freshRead : tail.sLoop.readU64 (tail.offer.argsBuf + TradeArgs.freshCtxOff) = freshCtx := by
    rw [tail.argsBase, TradeArgs.freshCtxOff, freshPtr, ← spC]
    exact matcherBackSetup_fresh cRoom tail.ctxAbove (Nat.le_trans tail.ctxHi (by decide)) tail.setup
  have writeFrame : MemStackOr tail.sLoop tail.sCore (fun _ => False) := by
    intro x hx
    apply writeBelow x
    intro h
    exact h.elim (fun hlt => hx (Or.inl (Nat.lt_of_lt_of_le hlt (spC ▸ stackRoom.2)))) False.elim
  have mem : MemStackOr sM tail.sCore (inSpan q.ctx AmmOff.size) :=
    cpiFrame.trans_same ((tail.frame.trans_same writeFrame).weaken (fun _ h => h.elim))
  have spLe : tail.sCore.stackSp.toNat ≤ sM.stackSp.toNat := by
    rw [spWrite, ← spC]
    exact tail.stackLe
  have slotEq : tail.sCore.slot = sM.slot := slotWrite.trans (tail.slot.trans slotC)
  have pf : QuadFrame f.dData mCore f.takerData f.lpData := dataMarket ▸ tail.quad
  obtain ⟨loopFresh, arraySetup, initialized⟩ := matcherBackSetup_initialized cRoom
    tail.ctxAbove (Nat.le_trans tail.ctxHi (by decide)) (spC ▸ pre.arrayAbove)
    pre.arraySetupAbove tail.setup
  have freshNat : freshCtx.toNat = sC.stackSp.toNat - 40 := by
    rw [freshPtr, ← spC]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change 40 ≤ sC.stackSp.toNat
      have := cRoom.1
      omega))
  have argsNat : tail.offer.argsBuf.toNat = sC.stackSp.toNat - 80 := by
    rw [tail.argsBase, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change 40 ≤ (sC.stackSp - 40).toNat
      rw [← spC] at freshPtr
      have h := freshPtr ▸ freshNat
      have := cRoom.1
      omega))]
    have h : (sC.stackSp - 40).toNat = sC.stackSp.toNat - 40 := by
      simpa only [freshPtr, ← spC] using freshNat
    rw [h]
    change sC.stackSp.toNat - 40 - 40 = sC.stackSp.toNat - 80
    omega
  have freshHi : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := cRoom.1
    have := cRoom.2
    omega
  have freshLe : tail.sCore.stackSp.toNat ≤ freshCtx.toNat := by
    rw [spWrite, freshPtr, ← spC]
    exact loopFresh
  have tightWrite := (matcherOfferWrite_facts_general (bound := freshCtx.toNat) (by
      rw [argsNat, freshNat]
      have := cRoom.1
      omega)
    (by omega) tail.write).1
  have freshAdd (off : UInt64) (h : off.toNat + 8 ≤ 40) :
      (freshCtx + off).toNat = freshCtx.toNat + off.toNat :=
    u64_add_toNat_noWrap (by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega)
  have freshWords (t : SvmState)
      (ht : Below tail.sCore t (QuadWall f.dData mCore f.takerData f.lpData)) :
      t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
      t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
      t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0) := by
    have eq (off : UInt64) (h : off.toNat + 8 ≤ 40) :
        t.readU64 (freshCtx + off) = tail.sLoop.readU64 (freshCtx + off) := by
      have addr := freshAdd off h
      exact (AbstractLiqMode1ExistsB.cell_eq ht (by omega) (by omega)
        (fun _ hx => AbstractLiqMode1ExistsB.stack_not_wall pf hx)).trans
        (tightWrite.readU64_eq_of_disj (by omega) (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega) (fun _ _ h => h.elim))
    rw [eq 0 (by decide), eq 8 (by decide), eq 16 (by decide), eq 24 (by decide), eq 32 (by decide)]
    simpa only [freshPtr, ← spC] using initialized
  have arrayWords (t : SvmState)
      (ht : Below tail.sCore t (QuadWall f.dData mCore f.takerData f.lpData))
      (i : Nat) (hi : i < f.k.toNat) :
      t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
        sM.readU64 (f.mktArr + UInt64.ofNat (i * 8)) := by
    have bound := pre.arrayHi
    have hi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have offNat : (UInt64.ofNat (i * 8)).toNat = i * 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have addr : (f.mktArr + UInt64.ofNat (i * 8)).toNat = f.mktArr.toNat + i * 8 := by
      rw [u64_add_toNat_noWrap (by omega), offNat]
    have afterCore := AbstractLiqMode1ExistsB.cell_eq ht (c := f.mktArr + UInt64.ofNat (i * 8))
      (by
        have := pre.arrayAbove
        omega) (by omega) (fun _ hx => AbstractLiqMode1ExistsB.stack_not_wall pf hx)
    have afterWrite := writeBelow.readU64_eq_of_disj (p := f.mktArr + UInt64.ofNat (i * 8))
      (by
        have := pre.arrayAbove
        rw [spC]
        omega) (by omega) (fun _ _ h => h.elim)
    have afterSetup := arraySetup.readU64_eq_of_disj (p := f.mktArr + UInt64.ofNat (i * 8))
      (by omega) (by omega) (fun _ _ h => h.elim)
    have afterCpi : sC.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
        sM.readU64 (f.mktArr + UInt64.ofNat (i * 8)) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      rw [writeback]
      have writable := arrayWindow x
        (by
          simp only [inSpan, UInt64.reduceToNat, addr] at hx
          omega)
        (by
          simp only [inSpan, UInt64.reduceToNat, addr] at hx
          omega)
      dsimp only [matcherInvocation] at writable
      rw [writable]
      rfl
    exact afterCore.trans (afterWrite.trans (afterSetup.trans afterCpi))
  have memP (x) (hx : QuadWall f.dData mCore f.takerData f.lpData x) :
      tail.sCore.mem x = sM.mem x := by
    have above : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun h =>
      (AbstractLiqMode1ExistsB.stack_not_wall pf h) hx)
    exact mem x (not_or.mpr ⟨Nat.not_lt.mpr above, pre.disjoint x hx⟩)
  have legTk (j : UInt64) (hj : j.toNat < 8) :
      Leg.read tail.sCore (legPtrAt f.takerData j) = Leg.read sM (legPtrAt f.takerData j) :=
    Leg.read_eq_of_mem_agree (pf.pfL.leg hj).vl
      (fun x hx => (memP x (Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl pf.pfL hj hx))))).symm)
  have legLp (j : UInt64) (hj : j.toNat < 8) :
      Leg.read tail.sCore (legPtrAt f.lpData j) = Leg.read sM (legPtrAt f.lpData j) :=
    Leg.read_eq_of_mem_agree (pf.pfS.leg hj).vl
      (fun x hx => (memP x (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl pf.pfS hj hx))))).symm)
  have rdD : Dex.read tail.sCore f.dData = Dex.read sM f.dData :=
    Dex.read_eq_of_mem_agree pf.pfL.vd (fun x hx => (memP x (Or.inl hx)).symm)
  have rdM : Market.read tail.sCore mCore = Market.read sM mCore :=
    Market.read_eq_of_mem_agree pf.pfL.vm (fun x hx => (memP x (Or.inr (Or.inl hx))).symm)
  have rdHTk : PortfolioHeader.read tail.sCore f.takerData = PortfolioHeader.read sM f.takerData :=
    PortfolioHeader.read_eq_of_mem_agree
      (SpanValid.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat from by decide) pf.pfL.vp)
      (fun x hx => (memP x (Or.inr (Or.inr (Or.inl (hdr_pfl hx))))).symm)
  have rdHLp : PortfolioHeader.read tail.sCore f.lpData = PortfolioHeader.read sM f.lpData :=
    PortfolioHeader.read_eq_of_mem_agree
      (SpanValid.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat from by decide) pf.pfS.vp)
      (fun x hx => (memP x (Or.inr (Or.inr (Or.inr (hdr_pfl hx))))).symm)
  have keyEq : readPubkey tail.sCore (AccountView.keyPtr market) =
      readPubkey sM (AccountView.keyPtr market) :=
    matcher_key_preserved pre.mktKeyValid mem pre.keyDisjoint
  let hBuilt : LpGrowCoreHyps 1040 kind (lpGrowHoMode q.takerIsLong) f.dData mCore
      f.takerData f.lpData tail.offer.argsBuf tail.sCore :=
    { D := pre.D, M := pre.M, HSell := pre.HSell, HBuy := pre.HBuy,
      LSell := pre.LSell, LBuy := pre.LBuy, slotSell := pre.slotSell, slotBuy := pre.slotBuy,
      mktKey := AccountView.keyPtr market, qty := fq, execPrice := px, freshCtx := freshCtx,
      modeValid := lpGrowHoMode_valid q.takerIsLong,
      hiSell := pre.hiSell, hiBuy := pre.hiBuy,
      room := ⟨spWrite ▸ tail.room.1, spWrite ▸ tail.room.2⟩,
      align := spWrite ▸ tail.align,
      modeRead := fun h => absurd h (by decide),
      argsRead := ⟨by simpa only [offerMarket] using rdMk, rdQty, rdPx, rdFresh.trans freshRead⟩,
      cSell := ⟨rdD.trans pre.cSell.rd, rdM.trans pre.cSell.rm, rdHTk.trans pre.cSell.rh,
        (legTk _ pre.hiSell).trans pre.cSell.rl, MemStackOr.refl _ _⟩,
      cBuy := ⟨rdD.trans pre.cBuy.rd, rdM.trans pre.cBuy.rm, rdHLp.trans pre.cBuy.rh,
        (legLp _ pre.hiBuy).trans pre.cBuy.rl, MemStackOr.refl _ _⟩,
      statusOk := pre.statusOk, oracleFresh := slotEq ▸ pre.oracleFresh,
      findSell := findLegLoop_of_mem_agree pf.pfL pre.M.marketId 0
        (fun x hx => memP x (Or.inr (Or.inr (Or.inl hx)))) pre.findSell,
      mktKeySell := pre.mktKeySell.trans keyEq.symm,
      mktKeyValid := pre.mktKeyValid, mktKeyNotStack := pre.mktKeyNotStack,
      mktKeyDisjBuy := pre.mktKeyDisjBuy, actSell := pre.actSell, sideSell := pre.sideSell,
      lpAlloc := fun hk => by
        obtain ⟨hM, hO, hFr⟩ := pre.lpAlloc hk
        refine ⟨fun j hj => ?_, fun j hj => ?_, hFr⟩
        · rw [legLp j hj]
          exact hM j hj
        · rw [legLp j (by
            have := pre.hiBuy
            omega)]
          exact hO j hj,
      lpHit := fun hk => by
        obtain ⟨hF, hM, hA⟩ := pre.lpHit hk
        exact ⟨findLegLoop_of_mem_agree pf.pfS pre.M.marketId 0
          (fun x hx => memP x (Or.inr (Or.inr (Or.inr hx)))) hF, hM.trans keyEq.symm, hA⟩,
      lpSide := by
        cases kind
        · exact pre.lpSide
        · exact pre.lpSide
        · exact pre.lpSide,
      oiPos := pre.oiPos, adlOk := pre.adlOk, mktSell := pre.mktSell,
      qtyPos := range.1, qtyLeCap := pre.qtyLeCap fq px range,
      remPos := pre.remPos fq px range, cntSell := keyEq.symm ▸ pre.cntSell fq px range,
      settleSell := pre.settleSell, settleBuy := keyEq.symm ▸ pre.settleBuy,
      fullMmSell := slotEq ▸ pre.fullMmSell fq px range,
      fullImSell := slotEq ▸ pre.fullImSell fq px range,
      fitsDebSell := keyEq.symm ▸ slotEq ▸ pre.fitsDebSell fq px range,
      clampOk := fun _ _ => ⟨im ▸ mm ▸ q.imMm, mark ▸ im ▸ mm ▸ q.hyps.mmb, range.2.2.2.2.2⟩,
      sprBound := pre.sprBound fq px range,
      sprPayBuy := keyEq.symm ▸ pre.sprPayBuy fq px range,
      sprRecvSell := keyEq.symm ▸ slotEq ▸ pre.sprRecvSell fq px range,
      sprPaySell := keyEq.symm ▸ slotEq ▸ pre.sprPaySell fq px range,
      sprRecvBuy := keyEq.symm ▸ pre.sprRecvBuy fq px range,
      feeNotBound := pre.feeNotBound fq px range, feeValBound := pre.feeValBound fq px range,
      feeOk := keyEq.symm ▸ pre.feeOk fq px range, cntBuy := keyEq.symm ▸ pre.cntBuy fq px range,
      rawBuyOvf := keyEq.symm ▸ pre.rawBuyOvf fq px range,
      fitsCredBuy := keyEq.symm ▸ slotEq ▸ pre.fitsCredBuy fq px range,
      freshNz := pre.freshNz,
      multiGateBuy := fun t ht hp hl hm hs => by
        have hg := pre.multiGateBuy fq px range t
          ⟨(mem.weaken (fun _ h => Or.inr h)).trans_same
            ((ht.1.to_memStackOr (Nat.le_trans spLe stackRoom.2)).weaken (fun _ h => Or.inl h)),
            Nat.le_trans ht.2 freshLe⟩
        rw [slotEq, keyEq] at hp hl ⊢
        rw [keyEq] at hm
        exact hg (freshWords t ht) (arrayWords t ht) hp hl hm
          (fun j hj hn => (hs j hj hn).trans (legLp j hj)),
      multiGateSell := fun h0 hNe hPaid t ht hp hl hm hs => by
        have hg := pre.multiGateSell fq px range h0 hNe hPaid t
          ⟨(mem.weaken (fun _ h => Or.inr h)).trans_same
            ((ht.1.to_memStackOr (Nat.le_trans spLe stackRoom.2)).weaken (fun _ h => Or.inl h)),
            Nat.le_trans ht.2 freshLe⟩
        rw [slotEq, keyEq] at hp hl ⊢
        rw [keyEq] at hm
        exact hg (freshWords t ht) (arrayWords t ht) hp hl hm
          (fun j hj hn => (hs j hj hn).trans (legTk j hj)) }
  exact ⟨hBuilt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, slotEq, keyEq⟩

end Percolator.Verify.TypedOp23LpGrowBridge

#print axioms Percolator.Verify.TypedOp23LpGrowBridge.build_lpGrowCoreHyps_postCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowBridge."
