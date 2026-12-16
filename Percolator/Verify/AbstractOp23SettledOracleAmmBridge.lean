import Percolator.Verify.AbstractOp23SettledOracleAmmHyps
import Percolator.Verify.AbstractReduceOnlyMatcherTail

/-!
Constructs `SettledMultiHyps 752` at the post-CPI Core entry state `tail.sCore` from pre-CPI
`SettledMatcherPreCoreHyps`, real `sysInvokeSignedC` writeback, `matcherBackSetup`, and
`matcherOfferWrite` — WITHOUT `entryK = kSide` or `posPnl = 0`, across BOTH modes (`1`, `4`),
BOTH taker directions, ANY `limitPrice`, and post-ADL `oi ≤ rawBasis`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledOracleAmmBridge

open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.AbstractReduceOnlyCoreHelpers LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.OracleAmmMatcher Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.AbstractOp23SettledHyps
open Percolator.Verify.AbstractOp23SettledOracleAmmHyps

/-- Transport pre-CPI `SettledMatcherPreCoreHyps` across real `sysInvokeSignedC`,
    `matcherBackSetup`, and `matcherOfferWrite` to build `SettledMultiHyps 752` at `tail.sCore`. -/
theorem build_settledMultiHyps_postCpi {sM sQuote tM sC : SvmState} {f : MatcherFront}
    (q : AdlReducingMatcher sQuote) (mCore : Ptr) (market : AccountView) (freshCtx : Ptr)
    (callbackFrame : MemStackOr sM tM (inSpan q.ctx AmmOff.size))
    (call : sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, tM.mem))
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (arrayWindow : ∀ x : Ptr,
      f.mktArr.toNat ≤ x.toNat → x.toNat < f.mktArr.toNat + f.k.toNat * 8 →
      cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) x
        (cpiModeOf sM (matcherInvocation sM f.wire)) = false)
    (pre : SettledMatcherPreCoreHyps f.dData mCore
      (offerLongPfl f.takerData f.lpData q.mode q.takerIsLong)
      (offerShortPfl f.takerData f.lpData q.mode q.takerIsLong)
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice q.mode q.takerIsLong f sM)
    (mark : pre.M.markPrice = q.mark) (im : pre.M.imBps = q.imBps) (mm : pre.M.mmBps = q.mmBps)
    (stackRoom : StackRoom sM 80) (freshPtr : freshCtx = sM.stackSp - 40)
    (tail : SettledMatcherTailReady f sC
      (tM.readU64 (q.ctx + AmmOff.quotesBase)) (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))))
    (hModeEq : tail.offer.mode = q.mode) (hSideEq : tail.offer.takerIsLong = q.takerIsLong)
    (hLimEq : tail.offer.limitPrice = q.limitPrice)
    (offerMarket : tail.offer.mkt = market) (dataMarket : AccountView.dataPtr tail.offer.mkt = mCore)
    (range : AdlQuoteRange pre.M q.maxQty q.limitPrice
      (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))) (tM.readU64 (q.ctx + AmmOff.quotesBase))
      q.mode q.takerIsLong) :
    let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
    let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
    let pL := offerLongPfl f.takerData f.lpData tail.offer.mode tail.offer.takerIsLong
    let pS := offerShortPfl f.takerData f.lpData tail.offer.mode tail.offer.takerIsLong
    ∃ H : SettledMultiHyps 752 tail.offer.mode f.dData (AccountView.dataPtr tail.offer.mkt)
        pL pS tail.offer.argsBuf tail.sCore,
      H.D = pre.D ∧ H.M = pre.M ∧ H.HL = pre.HL ∧ H.HS = pre.HS ∧
      H.LL = pre.LL ∧ H.LS = pre.LS ∧ H.slotL = pre.slotL ∧ H.slotS = pre.slotS ∧
      H.qty = fq ∧ H.execPrice = px ∧ tail.sCore.slot = sM.slot := by
  let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
  let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
  let pL := offerLongPfl f.takerData f.lpData q.mode q.takerIsLong
  let pS := offerShortPfl f.takerData f.lpData q.mode q.takerIsLong
  obtain ⟨_, _, _, proposal, callback, spC, _, _, slotC, writeback, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ sM sC syscall
  have proposalEq := (Prod.mk.inj (callback.symm.trans call)).2
  subst proposal
  have cpiFrame : MemStackOr sM sC (inSpan q.ctx AmmOff.size) := by
    intro x hx
    rw [writeback]
    split
    · exact callbackFrame x hx
    · rfl
  obtain ⟨writeBelow, spWrite, slotWrite, rdMk, rdMode, rdAw, rdQty, rdPx, rdFresh⟩ :=
    matcherOfferWrite_facts_general tail.argsBound (spC ▸ stackRoom.2) tail.write
  have cRoom : StackRoom sC 80 := ⟨spC ▸ stackRoom.1, spC ▸ stackRoom.2⟩
  have freshRead : tail.sLoop.readU64 (tail.offer.argsBuf + TradeArgs.freshCtxOff) = freshCtx := by
    rw [tail.argsBase, TradeArgs.freshCtxOff, freshPtr, ← spC]
    exact matcherBackSetup_fresh cRoom tail.ctxAbove (Nat.le_trans tail.ctxHi (by decide)) tail.setup
  have writeFrame : MemStackOr tail.sLoop tail.sCore (fun _ => False) :=
    MemBelowBoundOr.to_memStackOr (spC ▸ stackRoom.2) writeBelow
  have mem : MemStackOr sM tail.sCore (inSpan q.ctx AmmOff.size) :=
    cpiFrame.trans_same ((tail.frame.trans_same writeFrame).weaken (fun _ h => h.elim))
  have spLe : tail.sCore.stackSp.toNat ≤ sM.stackSp.toNat := by
    rw [spWrite, ← spC]
    exact tail.stackLe
  have slotEq : tail.sCore.slot = sM.slot := slotWrite.trans (tail.slot.trans slotC)
  have pf : QuadFrame f.dData mCore pL pS := by
    simpa only [dataMarket, hModeEq, hSideEq] using tail.quad
  obtain ⟨loopFresh, arraySetup, initialized⟩ := matcherBackSetup_initialized cRoom
    tail.ctxAbove (Nat.le_trans tail.ctxHi (by decide)) (spC ▸ pre.arrayAbove)
    pre.arraySetupAbove tail.setup
  have hi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have r1 := cRoom.1
  have r2 := cRoom.2
  have spN : sC.stackSp.toNat = sM.stackSp.toNat := congrArg UInt64.toNat spC
  have sub40 : (sC.stackSp - 40).toNat = sC.stackSp.toNat - 40 :=
    MathAuto.toNat_sub_eq (Nat.le_trans (by decide) r1)
  have freshNat : freshCtx.toNat = sC.stackSp.toNat - 40 := freshPtr ▸ spC ▸ sub40
  have argsNat : tail.offer.argsBuf.toNat = sC.stackSp.toNat - 80 := by
    rw [tail.argsBase, MathAuto.toNat_sub_eq (sub40 ▸ (by omega : 40 ≤ sC.stackSp.toNat - 40)), sub40]
    change sC.stackSp.toNat - 40 - 40 = sC.stackSp.toNat - 80
    omega
  have freshLe : tail.sCore.stackSp.toNat ≤ freshCtx.toNat := by
    rw [spWrite, freshPtr, ← spC]
    exact loopFresh
  have tightWrite := (matcherOfferWrite_facts_general (bound := freshCtx.toNat) (by omega)
    (by omega) tail.write).1
  have freshWords (t : SvmState) (ht : Below tail.sCore t (QuadWall f.dData mCore pL pS)) :
      t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
      t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
      t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0) := by
    have eq (off : UInt64) (h : off.toNat + 8 ≤ 40) :
        t.readU64 (freshCtx + off) = tail.sLoop.readU64 (freshCtx + off) := by
      have addr : (freshCtx + off).toNat = freshCtx.toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact (AbstractLiqMode1ExistsB.cell_eq ht (by omega) (by omega)
        (fun _ hx => AbstractLiqMode1ExistsB.stack_not_wall pf hx)).trans
        (tightWrite.readU64_eq_of_disj (by omega) (by omega) (fun _ _ h => h.elim))
    rw [eq 0 (by decide), eq 8 (by decide), eq 16 (by decide), eq 24 (by decide), eq 32 (by decide)]
    simpa only [freshPtr, ← spC] using initialized
  have arrayWords (t : SvmState) (ht : Below tail.sCore t (QuadWall f.dData mCore pL pS))
      (i : Nat) (hi : i < f.k.toNat) :
      t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
        sM.readU64 (f.mktArr + UInt64.ofNat (i * 8)) := by
    have bound := pre.arrayHi
    have above := pre.arrayAbove
    have offNat : (UInt64.ofNat (i * 8)).toNat = i * 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have addr : (f.mktArr + UInt64.ofNat (i * 8)).toNat = f.mktArr.toNat + i * 8 := by
      rw [u64_add_toNat_noWrap (by omega), offNat]
    have afterCore := AbstractLiqMode1ExistsB.cell_eq ht (c := f.mktArr + UInt64.ofNat (i * 8))
      (by omega) (by omega) (fun _ hx => AbstractLiqMode1ExistsB.stack_not_wall pf hx)
    have afterWrite := writeBelow.readU64_eq_of_disj (p := f.mktArr + UInt64.ofNat (i * 8))
      (by omega) (by omega) (fun _ _ h => h.elim)
    have afterSetup := arraySetup.readU64_eq_of_disj (p := f.mktArr + UInt64.ofNat (i * 8))
      (by omega) (by omega) (fun _ _ h => h.elim)
    have afterCpi : sC.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
        sM.readU64 (f.mktArr + UInt64.ofNat (i * 8)) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      simp only [inSpan, UInt64.reduceToNat, addr] at hx
      rw [writeback]
      have writable := arrayWindow x (by omega) (by omega)
      dsimp only [matcherInvocation] at writable
      rw [writable]
      rfl
    exact afterCore.trans (afterWrite.trans (afterSetup.trans afterCpi))
  have memP (x) (hx : QuadWall f.dData mCore pL pS x) : tail.sCore.mem x = sM.mem x := by
    have above : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun h =>
      (AbstractLiqMode1ExistsB.stack_not_wall pf h) hx)
    exact mem x (not_or.mpr ⟨Nat.not_lt.mpr above, pre.disjoint x hx⟩)
  obtain ⟨legL, cL, findL⟩ := AbstractReduceOnlyMatcherTail.matcher_pf_preserve pf.pfL
    (fun x hx => memP x (Or.inl hx)) (fun x hx => memP x (Or.inr (Or.inl hx)))
    (fun x hx => memP x (Or.inr (Or.inr (Or.inl hx)))) pre.hiL pre.cL pre.findL
  obtain ⟨legS, cS, findS⟩ := AbstractReduceOnlyMatcherTail.matcher_pf_preserve pf.pfS
    (fun x hx => memP x (Or.inl hx)) (fun x hx => memP x (Or.inr (Or.inl hx)))
    (fun x hx => memP x (Or.inr (Or.inr (Or.inr hx)))) pre.hiS pre.cS pre.findS
  have keyEq := matcher_key_preserved pre.mktKeyValid mem pre.keyDisjoint
  have hLim0 : (if tail.offer.limitPrice != 0 then (1 : UInt8) else 0) = 0 → q.limitPrice = 0 := by
    simp [hLimEq]
  let hBuilt : SettledMultiHyps 752 q.mode f.dData mCore pL pS tail.offer.argsBuf tail.sCore :=
    { D := pre.D, M := pre.M, HL := pre.HL, HS := pre.HS, LL := pre.LL, LS := pre.LS,
      slotL := pre.slotL, slotS := pre.slotS, mktKey := AccountView.keyPtr market,
      qty := fq, execPrice := px, freshCtx := freshCtx,
      allowWide := if tail.offer.limitPrice != 0 then 1 else 0,
      hiL := pre.hiL, hiS := pre.hiS,
      room := ⟨spWrite ▸ tail.room.1, spWrite ▸ tail.room.2⟩,
      align := spWrite ▸ tail.align,
      modeRead := fun hm => rdMode.trans (hModeEq.trans hm),
      argsRead := ⟨by simpa only [offerMarket] using rdMk, rdAw, rdQty, rdPx,
        rdFresh.trans freshRead⟩,
      cL := cL, cS := cS,
      statusOk := pre.statusOk,
      findL := findL, findS := findS,
      mktKeyL := pre.mktKeyL.trans keyEq.symm, mktKeyS := pre.mktKeyS.trans keyEq.symm,
      mktKeyValid := pre.mktKeyValid, mktKeyNotStack := pre.mktKeyNotStack,
      actL := pre.actL, actS := pre.actS, sideL := pre.sideL, sideS := pre.sideS,
      oiLPos := pre.adlL.1, oiSPos := pre.adlS.1,
      adlL := pre.adlL.2, adlS := pre.adlS.2, qtyPos := range.1,
      mktL := pre.mktL, mktS := pre.mktS,
      leL := pre.leL fq px range, leS := pre.leS fq px range,
      remPosL := pre.remPosL fq px range, remPosS := pre.remPosS fq px range,
      cntL := pre.cntL fq px range, cntS := pre.cntS fq px range,
      settleL := pre.settleL, settleS := pre.settleS,
      fullMmL := slotEq ▸ pre.fullMmL fq px range, fullImL := slotEq ▸ pre.fullImL fq px range,
      fullMmS := slotEq ▸ pre.fullMmS fq px range, fullImS := slotEq ▸ pre.fullImS fq px range,
      fitsRedL := slotEq ▸ pre.fitsRedL fq px range, fitsRedS := slotEq ▸ pre.fitsRedS fq px range,
      clampOk := fun hAw _ _ => by
        have h0 := hLim0 hAw
        have hDiv := range.2.2.2.2.2 h0
        rw [mark, im, mm] at hDiv ⊢
        refine ⟨q.imMm, ?_, hDiv⟩
        rw [UInt64.toNat_sub_of_le _ _ q.imMm]
        exact Nat.lt_trans (q.slip h0) q.mark.toNat_lt,
      sprBound := pre.sprBound fq px range,
      payS := slotEq ▸ pre.payS fq px range, recvL := slotEq ▸ pre.recvL fq px range,
      payL := slotEq ▸ pre.payL fq px range, recvS := slotEq ▸ pre.recvS fq px range,
      freshNz := fun _ _ => pre.freshNz,
      multiGateL := fun h0 hCmp t ht hp hl hm hs => by
        have hg := pre.multiGateL fq px range h0 hCmp t
          ⟨(mem.weaken (fun _ h => Or.inr h)).trans_same
            ((ht.1.to_memStackOr (Nat.le_trans spLe stackRoom.2)).weaken (fun _ h => Or.inl h)),
            Nat.le_trans ht.2 freshLe⟩
        rw [slotEq] at hp hl ⊢
        exact hg (freshWords t ht) (arrayWords t ht) hp hl hm
          (fun j hj hn => (hs j hj hn).trans (legL j hj)),
      multiGateS := fun h0 hCmp t ht hp hl hm hs => by
        have hg := pre.multiGateS fq px range h0 hCmp t
          ⟨(mem.weaken (fun _ h => Or.inr h)).trans_same
            ((ht.1.to_memStackOr (Nat.le_trans spLe stackRoom.2)).weaken (fun _ h => Or.inl h)),
            Nat.le_trans ht.2 freshLe⟩
        rw [slotEq] at hp hl ⊢
        exact hg (freshWords t ht) (arrayWords t ht) hp hl hm
          (fun j hj hn => (hs j hj hn).trans (legS j hj)) }
  rw [dataMarket, hModeEq, hSideEq]
  exact ⟨hBuilt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, slotEq⟩

end Percolator.Verify.AbstractOp23SettledOracleAmmBridge

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledOracleAmmBridge."
