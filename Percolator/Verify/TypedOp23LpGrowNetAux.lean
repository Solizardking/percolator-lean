import Percolator.Verify.TypedOp23LpGrowTradeCore

/-!
Shared helpers for `tradeNettedCore` (`mode = 4`) hand-off and LP-flip theorems:
- `legCloseCapU64` zero lemmas (unallocated, flat, opposite-side)
- `writeSubArgs_prefix_ok` & `writeSubArgs_modeQty_ok` (writing `subArgs` on stack)
- `buildSubHoHyps` (transporting `LpGrowCoreHyps 1040` into `subArgs`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowNetAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlReducePrims
open Percolator.Verify.TypedAdlTradeStep Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1HelpersB (findLegLoop_miss)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledSpMeta Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowTradeCore

theorem legCloseCapU64_zero_of_miss {m p : Ptr} {mid : UInt64} {targetSide : UInt8}
    {s : SvmState} (hMiss : findLegLoop p mid 0 s = .ok MAX_LEGS s) :
    legCloseCapU64 m p mid targetSide s = .ok 0 s := by
  unfold legCloseCapU64
  refine bind_step hMiss ?_
  simp only [show MAX_LEGS ≥ MAX_LEGS from UInt64.le_refl _, ↓reduceIte]
  rfl

theorem legCloseCapU64_zero_of_ne_side {m p : Ptr} {mid slot : UInt64} {targetSide : UInt8}
    {s : SvmState} (hHit : findLegLoop p mid 0 s = .ok slot s) (hLt : slot.toNat < 8)
    (hNe : (Leg.read s (legPtrAt p slot)).side ≠ targetSide) :
    legCloseCapU64 m p mid targetSide s = .ok 0 s := by
  unfold legCloseCapU64
  refine bind_step hHit ?_
  have hNge : ¬ (slot ≥ MAX_LEGS) := fun h => by
    have := UInt64.le_iff_toNat_le.mp h
    change 8 ≤ slot.toNat at this
    omega
  simp only [hNge, ↓reduceIte]
  have hRd : Leg.read s (legPtrAt p slot) = Leg.read s (legPtrAt p slot) := rfl
  refine bind_step (fieldRun Leg.side hRd) ?_
  simp only [bne_iff_ne.mpr hNe, ↓reduceIte]
  rfl

theorem lp_closeCap_zero {kind : LpStartKind} {reqMode : UInt8} {d m pSell pBuy args : Ptr}
    (qf : QuadFrame d m pSell pBuy) {s sX : SvmState}
    (H : LpGrowCoreHyps 1040 kind reqMode d m pSell pBuy args s)
    (hMem : MemStackOr s sX (fun _ => False)) :
    legCloseCapU64 m pBuy H.M.marketId (if reqMode == 2 then SIDE_SHORT else SIDE_LONG) sX =
      .ok 0 sX := by
  cases kind with
  | unalloc =>
    obtain ⟨hMiss, _, _⟩ := H.lpAlloc rfl
    exact legCloseCapU64_zero_of_miss (findLegLoop_miss pBuy H.M.marketId 0 sX fun j _ hj => by
      rw [Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hMem fun _ _ h => h]
      exact hMiss j hj)
  | flat =>
    obtain ⟨hHit, _, _⟩ := H.lpHit (by decide)
    have hHitX := findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
      hMem x (fun hF => hF.elim (fun hlt =>
        absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) hHit
    have hSideX : (Leg.read sX (legPtrAt pBuy H.slotBuy)).side = SIDE_FLAT := by
      rw [Leg.read_eq_of_memStackOr (qf.pfS.leg H.hiBuy).vl hMem fun _ _ h => h, H.cBuy.rl]
      exact H.lpSide
    exact legCloseCapU64_zero_of_ne_side hHitX H.hiBuy (by
      rw [hSideX]
      split
      · decide
      · decide)
  | sameSide =>
    obtain ⟨hHit, _, _⟩ := H.lpHit (by decide)
    have hHitX := findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
      hMem x (fun hF => hF.elim (fun hlt =>
        absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) hHit
    have hSideX : (Leg.read sX (legPtrAt pBuy H.slotBuy)).side = hoTargetSide reqMode := by
      rw [Leg.read_eq_of_memStackOr (qf.pfS.leg H.hiBuy).vl hMem fun _ _ h => h, H.cBuy.rl]
      exact H.lpSide.1
    exact legCloseCapU64_zero_of_ne_side hHitX H.hiBuy (by
      rw [hSideX]
      unfold hoTargetSide
      split
      · decide
      · decide)

/-- Write `(mktKey, execPrice, freshCtx)` into stack-allocated `subArgs`. -/
theorem writeSubArgs_hdr_ok {s : SvmState} {subArgs mktKey execPrice freshCtx : UInt64}
    {bound : Nat} (hFit : subArgs.toNat + 40 ≤ bound) (hHi : bound ≤ STACK_MEM_HI.toNat) :
    ∃ s2 s3 s4 : SvmState,
      TradeArgs.set_mktKey subArgs mktKey s = .ok () s2 ∧
      TradeArgs.set_execPrice subArgs execPrice s2 = .ok () s3 ∧
      TradeArgs.set_freshCtx subArgs freshCtx s3 = .ok () s4 ∧
      MemStackOr s s4 (fun _ => False) ∧
      MemBelowBoundOr bound s s4 (fun _ => False) ∧
      s4.stackSp = s.stackSp ∧ s4.slot = s.slot ∧
      s4.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey ∧
      s4.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice ∧
      s4.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx := by
  have hNw : subArgs.toNat + 40 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans hFit hHi) (by decide)
  let s2 := s.writeU64 (subArgs + 0) mktKey
  let s3 := s2.writeU64 (subArgs + 24) execPrice
  let s4 := s3.writeU64 (subArgs + 32) freshCtx
  have hB : MemBelowBoundOr bound s s4 (fun _ => False) :=
    ((below_writeU64_at (s := s) (c := 0) (by decide) hFit hNw).trans_same
      (below_writeU64_at (s := s2) (c := 24) (by decide) hFit hNw)).trans_same
      (below_writeU64_at (s := s3) (c := 32) (by decide) hFit hNw)
  have hOk64 (c : UInt64) (hc : c.toNat + 8 ≤ 40) : subArgs.toNat + c.toNat + 8 ≤ 2 ^ 64 := by omega
  refine ⟨s2, s3, s4, rfl, rfl, rfl,
    fun x hx => hB x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hHi)) Or.inr),
    hB, rfl, rfl, ?_, ?_, ?_⟩
  · change s4.readU64 (subArgs + 0) = mktKey
    rw [readU64_writeU64_field_disj _ subArgs 0 32 freshCtx (by decide) (hOk64 0 (by decide)) (hOk64 32 (by decide)),
      readU64_writeU64_field_disj _ subArgs 0 24 execPrice (by decide) (hOk64 0 (by decide)) (hOk64 24 (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  · change s4.readU64 (subArgs + 24) = execPrice
    rw [readU64_writeU64_field_disj _ subArgs 24 32 freshCtx (by decide) (hOk64 24 (by decide)) (hOk64 32 (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _

/-- Write `(mode, qty)` into `subArgs` while preserving `(mktKey, execPrice, freshCtx)`. -/
theorem writeSubArgs_modeQty_ok {s : SvmState} {subArgs mktKey execPrice freshCtx qty : UInt64}
    {mode : UInt8} {bound : Nat} (hFit : subArgs.toNat + 40 ≤ bound)
    (hHi : bound ≤ STACK_MEM_HI.toNat)
    (hMk : s.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey)
    (hPx : s.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice)
    (hFc : s.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx) :
    ∃ s5 s6 : SvmState,
      TradeArgs.set_mode subArgs mode s = .ok () s5 ∧
      TradeArgs.set_qty subArgs qty s5 = .ok () s6 ∧
      MemStackOr s s6 (fun _ => False) ∧
      MemBelowBoundOr bound s s6 (fun _ => False) ∧
      s6.stackSp = s.stackSp ∧ s6.slot = s.slot ∧
      s6.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey ∧
      s6.readU8 (subArgs + TradeArgs.modeOff) = mode ∧
      s6.readU64 (subArgs + TradeArgs.qtyOff) = qty ∧
      s6.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice ∧
      s6.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx := by
  have hNw : subArgs.toNat + 40 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans hFit hHi) (by decide)
  let s5 := s.writeU8 (subArgs + 8) mode
  let s6 := s5.writeU64 (subArgs + 16) qty
  have hB : MemBelowBoundOr bound s s6 (fun _ => False) :=
    (below_writeU8_at (s := s) (c := 8) (by decide) hFit hNw).trans_same
      (below_writeU64_at (s := s5) (c := 16) (by decide) hFit hNw)
  have hOk64 (c : UInt64) (hc : c.toNat + 8 ≤ 40) : subArgs.toNat + c.toNat + 8 ≤ 2 ^ 64 := by omega
  have hOk8 (c : UInt64) (hc : c.toNat + 1 ≤ 40) : subArgs.toNat + c.toNat + 1 ≤ 2 ^ 64 := by omega
  refine ⟨s5, s6, rfl, rfl,
    fun x hx => hB x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hHi)) Or.inr),
    hB, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change s6.readU64 (subArgs + 0) = mktKey
    rw [readU64_writeU64_field_disj _ subArgs 0 16 qty (by decide) (hOk64 0 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ subArgs 0 8 mode (by decide) (hOk64 0 (by decide)) (hOk8 8 (by decide))]
    exact hMk
  · change s6.readU8 (subArgs + 8) = mode
    rw [readU8_writeU64_field_disj _ subArgs 8 16 qty (by decide) (hOk8 8 (by decide)) (hOk64 16 (by decide))]
    exact mem_writeU8_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _
  · change s6.readU64 (subArgs + 24) = execPrice
    rw [readU64_writeU64_field_disj _ subArgs 24 16 qty (by decide) (hOk64 24 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ subArgs 24 8 mode (by decide) (hOk64 24 (by decide)) (hOk8 8 (by decide))]
    exact hPx
  · change s6.readU64 (subArgs + 32) = freshCtx
    rw [readU64_writeU64_field_disj _ subArgs 32 16 qty (by decide) (hOk64 32 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ subArgs 32 8 mode (by decide) (hOk64 32 (by decide)) (hOk8 8 (by decide))]
    exact hFc

/-- Transport `LpGrowCoreHyps 1040` across stack-only memory writes into `subArgs`. -/
def buildSubHoHyps {kind : LpStartKind} {reqMode : UInt8} {d m pSell pBuy args subArgs : Ptr}
    (qf : QuadFrame d m pSell pBuy) {s sSub : SvmState}
    (H : LpGrowCoreHyps 1040 kind reqMode d m pSell pBuy args s)
    (hMem : MemStackOr s sSub (fun _ => False)) (hBel : Below s sSub (fun _ => False))
    (hSl : sSub.slot = s.slot) (hRoom : StackRoom sSub 960) (hAl : sSub.stackSp.toNat % 8 = 0)
    (hMd : sSub.readU8 (subArgs + TradeArgs.modeOff) = reqMode)
    (hArgs : sSub.readU64 (subArgs + TradeArgs.mktKeyOff) = H.mktKey ∧
      sSub.readU64 (subArgs + TradeArgs.qtyOff) = H.qty ∧
      sSub.readU64 (subArgs + TradeArgs.execPriceOff) = H.execPrice ∧
      sSub.readU64 (subArgs + TradeArgs.freshCtxOff) = H.freshCtx) :
    LpGrowMode23Hyps kind reqMode d m pSell pBuy subArgs sSub :=
  have cS := H.cSell.stackOnly (qf.pfL.leg H.hiSell) hMem
  have cB := H.cBuy.stackOnly (qf.pfS.leg H.hiBuy) hMem
  have hMk : readPubkey sSub H.mktKey = readPubkey s H.mktKey := by
    simpa only [u64_add_0] using
      hMem.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
  { D := H.D, M := H.M, HSell := H.HSell, HBuy := H.HBuy, LSell := H.LSell, LBuy := H.LBuy,
    slotSell := H.slotSell, slotBuy := H.slotBuy, mktKey := H.mktKey, qty := H.qty,
    execPrice := H.execPrice, freshCtx := H.freshCtx, modeValid := H.modeValid,
    hiSell := H.hiSell, hiBuy := H.hiBuy, room := hRoom, align := hAl,
    modeRead := fun _ => hMd, argsRead := hArgs,
    cSell := ⟨cS.rd, cS.rm, cS.rh, cS.rl, MemStackOr.refl _ _⟩,
    cBuy := ⟨cB.rd, cB.rm, cB.rh, cB.rl, MemStackOr.refl _ _⟩,
    statusOk := H.statusOk, oracleFresh := hSl ▸ H.oracleFresh,
    findSell := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
      hMem x (fun hF => hF.elim (fun hlt =>
        absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findSell,
    mktKeySell := H.mktKeySell.trans hMk.symm, mktKeyValid := H.mktKeyValid,
    mktKeyNotStack := H.mktKeyNotStack, mktKeyDisjBuy := H.mktKeyDisjBuy,
    actSell := H.actSell, sideSell := H.sideSell,
    lpAlloc := fun hk => by
      obtain ⟨hM, hO, hFr⟩ := H.lpAlloc hk
      refine ⟨fun j hj => ?_, fun j hj => ?_, hFr⟩
      · rw [Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hMem fun _ _ h => h]
        exact hM j hj
      · rw [Leg.read_eq_of_memStackOr (qf.pfS.leg (by
            have := H.hiBuy
            omega)).vl hMem fun _ _ h => h]
        exact hO j hj,
    lpHit := fun hk => by
      obtain ⟨hF, hM, hA⟩ := H.lpHit hk
      exact ⟨findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
        hMem x (fun hF => hF.elim (fun hlt =>
          absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) hF,
        hM.trans hMk.symm, hA⟩,
    lpSide := by
      cases kind with
      | unalloc => trivial
      | flat => exact H.lpSide
      | sameSide => exact H.lpSide,
    oiPos := H.oiPos, adlOk := H.adlOk, mktSell := H.mktSell,
    qtyPos := H.qtyPos, qtyLeCap := H.qtyLeCap, remPos := H.remPos,
    cntSell := hMk ▸ H.cntSell, settleSell := H.settleSell, settleBuy := hMk ▸ H.settleBuy,
    fullMmSell := hSl ▸ H.fullMmSell, fullImSell := hSl ▸ H.fullImSell,
    fitsDebSell := hSl ▸ hMk ▸ H.fitsDebSell, clampOk := H.clampOk, sprBound := H.sprBound,
    sprPayBuy := hMk ▸ H.sprPayBuy, sprRecvSell := hSl ▸ hMk ▸ H.sprRecvSell,
    sprPaySell := hSl ▸ hMk ▸ H.sprPaySell, sprRecvBuy := hMk ▸ H.sprRecvBuy,
    feeNotBound := H.feeNotBound, feeValBound := H.feeValBound, feeOk := hMk ▸ H.feeOk,
    cntBuy := hMk ▸ H.cntBuy, rawBuyOvf := hMk ▸ H.rawBuyOvf,
    fitsCredBuy := hSl ▸ hMk ▸ H.fitsCredBuy, freshNz := H.freshNz,
    multiGateBuy := fun t hBt hPt hLt hMt hSib => by
      have hg := H.multiGateBuy t ((Below.weaken (fun _ h => h.elim) hBel).trans hBt)
      simp only [hSl, hMk] at hPt hLt hMt ⊢
      exact hg hPt hLt hMt fun j hj hNe =>
        (hSib j hj hNe).trans (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hMem fun _ _ h => h),
    multiGateSell := fun h0 hNe hPd t hBt hPt hLt hMt hSib => by
      have hg := H.multiGateSell h0 hNe hPd t ((Below.weaken (fun _ h => h.elim) hBel).trans hBt)
      simp only [hSl, hMk] at hPt hLt hMt ⊢
      exact hg hPt hLt hMt fun j hj hNe =>
        (hSib j hj hNe).trans (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hMem fun _ _ h => h) }

theorem subArgs_read_after_cap {s4 sR : SvmState} {subArgs : Ptr} {bound : Nat}
    (hSp4 : s4.stackSp = subArgs) (hFit : subArgs.toNat + 40 ≤ bound)
    (hHi : bound ≤ STACK_MEM_HI.toNat) (hB : MemBelowSpOr s4 sR (fun _ => False))
    {off : UInt64} (hoff : off.toNat + 8 ≤ 40) :
    sR.readU64 (subArgs + off) = s4.readU64 (subArgs + off) := by
  have hNw : subArgs.toNat + off.toNat + 8 ≤ 2 ^ 64 := by
    have := Nat.le_trans (Nat.le_trans hFit hHi) (by decide : STACK_MEM_HI.toNat ≤ 2 ^ 64)
    omega
  have ha : (subArgs + off).toNat = subArgs.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  exact readU64_eq_of_mem_agree (by omega) fun x hx => hB x fun h => by
    rcases h with hlt | hF
    · rw [hSp4] at hlt
      exact absurd hlt (Nat.not_lt_of_le (by
        have := hx.1
        omega))
    · exact hF.elim

theorem step_net_ho {s sA sR s6 sPost : SvmState} {k1 k2 k3 k4 : Nat}
    (spA : StackStep s sA k1) (hSpNat : s6.stackSp.toNat ≤ sA.stackSp.toNat - 40)
    (hSpR : sA.stackSp.toNat - 40 - k2 ≤ sR.stackSp.toNat)
    (hSp6 : s6.stackSp = sR.stackSp) (spCore : StackStep s6 sPost k3)
    (hk : k1 + 40 + k2 + k3 ≤ k4) : StackStep s sPost k4 := by
  rcases spA with ⟨a1, b1⟩
  rcases spCore with ⟨a3, b3⟩
  have h6n : s6.stackSp.toNat = sR.stackSp.toNat := congrArg UInt64.toNat hSp6
  rw [h6n] at a3 b3 hSpNat
  exact ⟨by omega, by omega⟩

theorem min_eq_qty {qty cap : UInt64} (hle : qty ≤ cap) :
    (if qty < cap then qty else cap) = qty := by
  by_cases h : qty < cap
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    exact UInt64.le_antisymm (UInt64.not_lt.mp h) hle

end Percolator.Verify.TypedOp23LpGrowNetAux

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowNetAux."
