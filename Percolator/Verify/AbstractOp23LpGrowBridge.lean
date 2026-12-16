import Percolator.Verify.AbstractOp23LpGrowPreHyps

/-!
Constructs `LpGrowCoreHyps 1040` at the post-CPI Core entry state `tail.sCore` from pre-CPI
`LpGrowMatcherPreCoreHyps`, real `sysInvokeSignedC` writeback, `matcherBackSetup`, and
`matcherOfferWrite` — covering Case A (LP open from flat/unallocated) and Case B (LP grow same side),
both taker directions (`takerIsLong = 0` close-Long and `takerIsLong ≠ 0` close-Short), post-ADL
markets, and arbitrary unsettled PnL, with Astra-safe stack bound `t.stackSp.toNat ≤ freshCtx.toNat`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowBridge

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator.OracleAmmMatcher
open Percolator.Core.Kernels Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractOp23LpGrowModel Percolator.Verify.AbstractOp23LpGrowHyps
open Percolator.Verify.AbstractOp23LpGrowMatcher Percolator.Verify.AbstractOp23LpGrowPreHyps
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1ExistsA (hdr_pfl)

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
  intro px fq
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
  have hi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have spCNat : sC.stackSp.toNat = sM.stackSp.toNat := congrArg UInt64.toNat spC
  have cRoom : StackRoom sC 80 := ⟨spC ▸ stackRoom.1, spC ▸ stackRoom.2⟩
  have r1 := cRoom.1
  have r2 := cRoom.2
  obtain ⟨writeBelow, spWrite, slotWrite, rdMk, _, _, rdQty, rdPx, rdFresh⟩ :=
    matcherOfferWrite_facts_general tail.argsBound r2 tail.write
  have ctxHi := Nat.le_trans tail.ctxHi (Nat.le_of_lt hi64)
  have freshRead : tail.sLoop.readU64 (tail.offer.argsBuf + TradeArgs.freshCtxOff) = freshCtx := by
    rw [tail.argsBase, TradeArgs.freshCtxOff, freshPtr, ← spC]
    exact matcherBackSetup_fresh cRoom tail.ctxAbove ctxHi tail.setup
  have writeFrame : MemStackOr tail.sLoop tail.sCore (fun _ => False) := fun x hx =>
    writeBelow x fun h => h.elim (fun hlt => hx (Or.inl (Nat.lt_of_lt_of_le hlt r2))) False.elim
  have mem : MemStackOr sM tail.sCore (inSpan q.ctx AmmOff.size) :=
    cpiFrame.trans_same ((tail.frame.trans_same writeFrame).weaken (fun _ h => h.elim))
  have spLe : tail.sCore.stackSp.toNat ≤ sM.stackSp.toNat := spWrite ▸ spC ▸ tail.stackLe
  have slotEq : tail.sCore.slot = sM.slot := slotWrite.trans (tail.slot.trans slotC)
  have pf : QuadFrame f.dData mCore f.takerData f.lpData := dataMarket ▸ tail.quad
  obtain ⟨loopFresh, arraySetup, initialized⟩ := matcherBackSetup_initialized cRoom
    tail.ctxAbove ctxHi (spC ▸ pre.arrayAbove) pre.arraySetupAbove tail.setup
  have sub40 : (sC.stackSp - 40).toNat = sC.stackSp.toNat - 40 :=
    MathAuto.toNat_sub_eq (Nat.le_trans (by decide) r1)
  have freshNat : freshCtx.toNat = sC.stackSp.toNat - 40 := freshPtr ▸ spC ▸ sub40
  have argsNat : tail.offer.argsBuf.toNat = sC.stackSp.toNat - 80 := by
    rw [tail.argsBase, MathAuto.toNat_sub_eq (sub40 ▸ Nat.le_sub_of_add_le r1), sub40]
    exact Nat.sub_sub _ 40 40
  have freshLe : tail.sCore.stackSp.toNat ≤ freshCtx.toNat := spWrite ▸ freshPtr ▸ spC ▸ loopFresh
  have tightWrite := (matcherOfferWrite_facts_general (bound := freshCtx.toNat) (by omega) (by omega)
    tail.write).1
  have arrayAbove := pre.arrayAbove
  have arrayHi := pre.arrayHi
  have cellEq (a : Ptr) (h1 : tail.sCore.stackSp.toNat ≤ a.toNat)
      (h2 : a.toNat + 8 ≤ STACK_MEM_HI.toNat) (t : SvmState)
      (ht : Below tail.sCore t (QuadWall f.dData mCore f.takerData f.lpData)) :
      t.readU64 a = tail.sCore.readU64 a :=
    AbstractLiqMode1ExistsB.cell_eq ht h1 h2 fun _ hx => AbstractLiqMode1ExistsB.stack_not_wall pf hx
  have freshWords (t : SvmState)
      (ht : Below tail.sCore t (QuadWall f.dData mCore f.takerData f.lpData)) :
      t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
      t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
      t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0) := by
    have eq (off : UInt64) (h : off.toNat + 8 ≤ 40) :
        t.readU64 (freshCtx + off) = tail.sLoop.readU64 (freshCtx + off) := by
      have addr : (freshCtx + off).toNat = freshCtx.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      exact (cellEq _ (by omega) (by omega) t ht).trans
        (tightWrite.readU64_eq_of_disj (by omega) (by omega) fun _ _ h => h.elim)
    rw [eq 0 (by decide), eq 8 (by decide), eq 16 (by decide), eq 24 (by decide), eq 32 (by decide)]
    simpa only [freshPtr, ← spC] using initialized
  have arrayWords (t : SvmState)
      (ht : Below tail.sCore t (QuadWall f.dData mCore f.takerData f.lpData))
      (i : Nat) (hi : i < f.k.toNat) :
      t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
        sM.readU64 (f.mktArr + UInt64.ofNat (i * 8)) := by
    have offNat : (UInt64.ofNat (i * 8)).toNat = i * 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have addr : (f.mktArr + UInt64.ofNat (i * 8)).toNat = f.mktArr.toNat + i * 8 := by
      rw [u64_add_toNat_noWrap (by omega), offNat]
    refine (cellEq _ (by omega) (by omega) t ht).trans
      ((writeBelow.readU64_eq_of_disj (by omega) (by omega) fun _ _ h => h.elim).trans
      ((arraySetup.readU64_eq_of_disj (by omega) (by omega) fun _ _ h => h.elim).trans
      (readU64_eq_of_memEqRange (by omega) fun x hx => ?_)))
    simp only [inSpan, UInt64.reduceToNat, addr] at hx
    have writable := arrayWindow x (by omega) (by omega)
    dsimp only [matcherInvocation] at writable
    rw [writeback, writable]
    rfl
  have memP (x) (hx : QuadWall f.dData mCore f.takerData f.lpData x) : tail.sCore.mem x = sM.mem x :=
    mem x (not_or.mpr ⟨fun h => (AbstractLiqMode1ExistsB.stack_not_wall pf h) hx, pre.disjoint x hx⟩)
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
  have gate (t : SvmState) (ht : Below tail.sCore t (QuadWall f.dData mCore f.takerData f.lpData)) :
      MemStackOr sM t (fun x => QuadWall f.dData mCore f.takerData f.lpData x ∨
        inSpan q.ctx AmmOff.size x) ∧ t.stackSp.toNat ≤ freshCtx.toNat :=
    ⟨(mem.weaken (fun _ h => Or.inr h)).trans_same
      ((ht.1.to_memStackOr (Nat.le_trans spLe stackRoom.2)).weaken (fun _ h => Or.inl h)),
      Nat.le_trans ht.2 freshLe⟩
  refine ⟨{ pre with
      mktKey := AccountView.keyPtr market, qty := fq, execPrice := px, freshCtx := freshCtx,
      modeValid := lpGrowHoMode_valid q.takerIsLong,
      room := ⟨spWrite ▸ tail.room.1, spWrite ▸ tail.room.2⟩,
      align := spWrite ▸ tail.align,
      modeRead := fun h => absurd h (by decide),
      argsRead := ⟨by simpa only [offerMarket] using rdMk, rdQty, rdPx, rdFresh.trans freshRead⟩,
      cSell := ⟨rdD.trans pre.cSell.rd, rdM.trans pre.cSell.rm, rdHTk.trans pre.cSell.rh,
        (legTk _ pre.hiSell).trans pre.cSell.rl, MemStackOr.refl _ _⟩,
      cBuy := ⟨rdD.trans pre.cBuy.rd, rdM.trans pre.cBuy.rm, rdHLp.trans pre.cBuy.rh,
        (legLp _ pre.hiBuy).trans pre.cBuy.rl, MemStackOr.refl _ _⟩,
      oracleFresh := slotEq ▸ pre.oracleFresh,
      findSell := findLegLoop_of_mem_agree pf.pfL pre.M.marketId 0
        (fun x hx => memP x (Or.inr (Or.inr (Or.inl hx)))) pre.findSell,
      mktKeySell := pre.mktKeySell.trans keyEq.symm,
      lpAlloc := fun hk => by
        obtain ⟨hM, hO, hFr⟩ := pre.lpAlloc hk
        refine ⟨fun j hj => ?_, fun j hj => ?_, hFr⟩
        · rw [legLp j hj]
          exact hM j hj
        · rw [legLp j (Nat.lt_trans hj pre.hiBuy)]
          exact hO j hj,
      lpHit := fun hk => by
        obtain ⟨hF, hM, hA⟩ := pre.lpHit hk
        exact ⟨findLegLoop_of_mem_agree pf.pfS pre.M.marketId 0
          (fun x hx => memP x (Or.inr (Or.inr (Or.inr hx)))) hF, hM.trans keyEq.symm, hA⟩,
      lpSide := by
        cases kind
        all_goals exact pre.lpSide,
      qtyPos := range.1, qtyLeCap := pre.qtyLeCap fq px range,
      remPos := pre.remPos fq px range, cntSell := keyEq.symm ▸ pre.cntSell fq px range,
      settleBuy := keyEq.symm ▸ pre.settleBuy,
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
      multiGateBuy := fun t ht hp hl hm hs => by
        rw [slotEq, keyEq] at hp hl ⊢
        rw [keyEq] at hm
        exact pre.multiGateBuy fq px range t (gate t ht) (freshWords t ht) (arrayWords t ht) hp hl hm
          (fun j hj hn => (hs j hj hn).trans (legLp j hj)),
      multiGateSell := fun h0 hNe hPaid t ht hp hl hm hs => by
        rw [slotEq, keyEq] at hp hl ⊢
        rw [keyEq] at hm
        exact pre.multiGateSell fq px range h0 hNe hPaid t (gate t ht) (freshWords t ht)
          (arrayWords t ht) hp hl hm (fun j hj hn => (hs j hj hn).trans (legTk j hj)) },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, slotEq, keyEq⟩

end Percolator.Verify.AbstractOp23LpGrowBridge

#print axioms Percolator.Verify.AbstractOp23LpGrowBridge.build_lpGrowCoreHyps_postCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowBridge."
