import Percolator.Verify.AbstractCompanionOco
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompanionLimitRetrace
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.Math Percolator LimitMatcher AbstractCompanionOco

private theorem placeTail {d slot : UInt64} {ty mk fl oco : UInt8} {mid lim trig rem exp pa : UInt64}
    {s t : SvmState} (hd : d.toNat + 896 ≤ 2 ^ 64) (hs : slot < MAX_ORDERS)
    (ho : oco ≠ OCO_NONE → oco.toUInt64 < MAX_ORDERS ∧ oco.toUInt64 ≠ slot)
    (h : (clearOrderSlot d slot >>= fun _ => do
      let op := orderPtrAt d slot
      storeU8 op OrdOff.active 1
      storeU8 op OrdOff.orderType ty
      storeU8 op OrdOff.makerIsBuy (if mk != 0 then 1 else 0)
      storeU8 op OrdOff.flags (fl &&& 0x1F)
      storeU8 op OrdOff.ocoLink oco
      storeU64 op OrdOff.marketId mid
      storeU64 op OrdOff.limitPrice lim
      storeU64 op OrdOff.triggerPrice trig
      storeU64 op OrdOff.remainingQty rem
      storeU64 op OrdOff.expirySlot exp
      storeU64 op OrdOff.paramA pa
      storeU64 op OrdOff.lastFillSlot 0
      if oco != OCO_NONE then
        storeU8 (orderPtrAt d oco.toUInt64) OrdOff.ocoLink slot.toUInt8) s = .ok () t) :
    t.readU8 (orderPtrAt d slot + OrdOff.flags) = fl &&& 0x1F := by
  obtain ⟨_, s1, _, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec +split h
  all_goals
    have bJ := orderBounds hd hs
    try
      have hsn := ho (by assumption)
      have bS := orderBounds hd hsn.1
      have sep := orderSep hd hs hsn.1 hsn.2
      generalize orderPtrAt d oco.toUInt64 = ps at *
    generalize orderPtrAt d slot = pj at *
    svm_frame_close

/-- Callers can never forge `OrdFlag.triggered`: `PlaceOrder` stores `flags &&& 0x1F`. -/
theorem placeOrder_clears_triggered_flag {input : Ptr} {s t : SvmState} {ctx owner : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (parsed : parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, prog) s)
    (hd : ctx.dataPtr.toNat + 896 ≤ 2 ^ 64) (h : handlePlaceOrder input s = .ok () t) :
    let slot := (s.readU8 (ix.ptr + 1)).toUInt64
    t.readU8 (orderPtrAt ctx.dataPtr slot + OrdOff.flags) = s.readU8 (ix.ptr + 4) &&& 0x1F ∧
    t.readU8 (orderPtrAt ctx.dataPtr slot + OrdOff.flags) &&& OrdFlag.triggered = 0 := by
  suffices out : t.readU8 (orderPtrAt ctx.dataPtr (s.readU8 (ix.ptr + 1)).toUInt64 + OrdOff.flags) =
      s.readU8 (ix.ptr + 4) &&& 0x1F by
    refine ⟨out, ?_⟩
    rw [out]
    generalize s.readU8 (ix.ptr + 4) = x
    revert x
    decide
  unfold handlePlaceOrder at h
  svm_symexec +split h
  all_goals
    cases parsed.symm.trans hparse
    refine placeTail hd hreq_7 (fun hn => ?_) h
    first
      | exact ‹(s.readU8 (ix.ptr + 5)).toUInt64 < MAX_ORDERS ∧
          (s.readU8 (ix.ptr + 5)).toUInt64 ≠ (s.readU8 (ix.ptr + 1)).toUInt64›
      | exact absurd hn ‹¬ s.readU8 (ix.ptr + 5) ≠ OCO_NONE›

private theorem bind_load8 {α : Type} {p o : Ptr} {f : UInt8 → SolanaM α} {s t : SvmState} {a : α}
    (h : f (s.readU8 (p + o)) s = .ok a t) : (loadU8 p o >>= f) s = .ok a t := (bind_ok_iff ..).mpr ⟨_, s, rfl, h⟩
private theorem bind_load64 {α : Type} {p o : Ptr} {f : UInt64 → SolanaM α} {s t : SvmState} {a : α}
    (h : f (s.readU64 (p + o)) s = .ok a t) : (loadU64 p o >>= f) s = .ok a t := (bind_ok_iff ..).mpr ⟨_, s, rfl, h⟩
private theorem bind_store8 {α : Type} {p o : Ptr} {v : UInt8} {f : Unit → SolanaM α} {s t : SvmState} {a : α}
    (h : f () (s.writeU8 (p + o) v) = .ok a t) : (storeU8 p o v >>= f) s = .ok a t :=
  (bind_ok_iff ..).mpr ⟨(), _, rfl, h⟩
private theorem bind_store64 {α : Type} {p o : Ptr} {v : UInt64} {f : Unit → SolanaM α} {s t : SvmState} {a : α}
    (h : f () (s.writeU64 (p + o) v) = .ok a t) : (storeU64 p o v >>= f) s = .ok a t :=
  (bind_ok_iff ..).mpr ⟨(), _, rfl, h⟩

private def commitState (d q j rem fillQty execP : UInt64) (s2 : SvmState) : SvmState :=
  let sA := s2.writeU64 (orderPtrAt d j + OrdOff.remainingQty) (rem - fillQty)
  let sB := if rem - fillQty == 0 then (sA.writeU8 (orderPtrAt d j + OrdOff.active) 0).writeU8
      (orderPtrAt d j + OrdOff.ocoLink) OCO_NONE else sA
  (sB.writeU64 (d + q) execP).writeU64 (d + (q + 8)) fillQty

private theorem postCommit_reads {d q j rem fillQty execP : UInt64} {s2 : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hq : q.toNat + 16 ≤ 144) (hj : j < MAX_ORDERS) :
    let t := commitState d q j rem fillQty execP s2
    t.readU64 (orderPtrAt d j + OrdOff.remainingQty) = rem - fillQty ∧
    t.readU64 (d + q) = execP ∧ t.readU64 (d + q + 8) = fillQty := by
  have hOpGe := orderBounds hd hj
  unfold commitState
  dsimp only
  rw [← UInt64.add_assoc d q 8]
  simp only [OrdOff.remainingQty, OrdOff.active, OrdOff.ocoLink]
  by_cases hz : rem - fillQty = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte]
    exact ⟨by svm_raw_read, by svm_raw_read, by svm_raw_read⟩
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by svm_raw_read, by svm_raw_read, by svm_raw_read⟩

private theorem latchedTail_ok
    {d q j now maxDelta execP rem maxQty takerLim markP mid : UInt64} {mode takerIsLong flags otype : UInt8}
    {s2 : SvmState} (hExecB : (execP == 0 || decide (execP > MAX_PRICE)) = false)
    (hBandB : (!(((mode == 1) || (mode == 4)) && (takerLim != 0)) &&
      decide ((if execP ≥ markP then execP - markP else markP - execP) > maxDelta)) = false)
    (hLim : takerLim ≠ 0 →
      (((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) = true → execP ≤ takerLim) ∧
      (((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) = false → takerLim ≤ execP))
    (hFokB : ((flags &&& OrdFlag.fillOrKill) != 0) = false)
    (hFillNz : ((if maxQty < rem then maxQty else rem) == 0) = false)
    (hNotTwap : (otype == OrdType.twap) = false)
    (hOco : s2.readU8 (orderPtrAt d j + OrdOff.ocoLink) = OCO_NONE) :
    (if execP == 0 || decide (execP > MAX_PRICE) then pure false
      else if !((mode == 1 || mode == 4) && takerLim != 0) &&
          decide ((if execP ≥ markP then execP - markP else markP - execP) > maxDelta) then pure false
      else (do
        if takerLim != 0 then
          if ((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) && execP > takerLim then
            return false
          if !((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) && execP < takerLim then
            return false
        if ((flags &&& OrdFlag.fillOrKill) != 0) && maxQty < rem then return false
        let fq := if maxQty < rem then maxQty else rem
        if fq == 0 then return false
        ocoCommit d q j mid rem fq execP now otype)) s2 =
      .ok true (commitState d q j rem (if maxQty < rem then maxQty else rem) execP s2) := by
  simp only [hExecB, hBandB, Bool.false_eq_true, ↓reduceIte]
  have hCommit : (do
      if ((flags &&& OrdFlag.fillOrKill) != 0) && maxQty < rem then return false
      let fq := if maxQty < rem then maxQty else rem
      if fq == 0 then return false
      ocoCommit d q j mid rem fq execP now otype) s2 =
        .ok true (commitState d q j rem (if maxQty < rem then maxQty else rem) execP s2) := by
    simp only [hFokB, hFillNz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold ocoCommit commitState
    have hOcoLt : ¬ (OCO_NONE.toUInt64 < MAX_ORDERS) := by decide
    apply bind_load8
    apply bind_store64
    by_cases hz : rem - (if maxQty < rem then maxQty else rem) = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte, hNotTwap, hOco, hOcoLt, Bool.false_eq_true]
      exact bind_store8 (bind_store8 (bind_store64 (bind_store64 rfl)))
    · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, hNotTwap, hOco, hOcoLt]
      exact bind_store64 (bind_store64 rfl)
  by_cases htl : takerLim = 0
  · simpa [htl] using hCommit
  · have ⟨hB, hS⟩ := hLim htl
    simp only [bne_iff_ne.mpr htl, ↓reduceIte]
    cases hdir : ((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0))
    · have hngt : ¬ (execP < takerLim) := fun h =>
        Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp (hS hdir)) (UInt64.lt_iff_toNat_lt.mp h)
      simpa [hngt] using hCommit
    · have hngt : ¬ (execP > takerLim) := fun h =>
        Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp (hB hdir)) (UInt64.lt_iff_toNat_lt.mp h)
      simpa [hngt] using hCommit

/-- Positive retracement theorem for `#97`: once `OrdFlag.triggered` is set on a `stopLoss`, `takeProfit`, or
`trailingStop` order slot, `tryFillOrderSlot` succeeds constructively with `.ok true t` and commits the fill
with ZERO hypothesis on the trigger predicate (`fired` may be `false` after price retracement). -/
theorem tryFillOrderSlot_latched_stop_fills_after_retrace
    {d o q j now maxDelta execP : UInt64} {s s1 s2 : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (hAct : s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0)
    (hMid : s.readU64 (orderPtrAt d j + OrdOff.marketId) = s.readU64 (o + 8))
    (hRem : s.readU64 (orderPtrAt d j + OrdOff.remainingQty) ≠ 0)
    (hExp : s.readU64 (orderPtrAt d j + OrdOff.expirySlot) = 0 ∨
      now ≤ s.readU64 (orderPtrAt d j + OrdOff.expirySlot))
    (hOpp : (s.readU8 (orderPtrAt d j + OrdOff.makerIsBuy) != 0) ≠
      ((s.readU8 o != 1 && s.readU8 (o + 1) != 0) || (s.readU8 o == 1 && s.readU8 (o + 1) == 0)))
    (hLatched : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.triggered ≠ 0)
    (hRed : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.reduceOnly = 0 ∨ s.readU8 o = 1)
    (hPause : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.pauseOnRamp = 0 ∨
      s.readU8 (o + 2) &&& 3 = 0)
    (hPost : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.postOnly = 0)
    (hFok : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.fillOrKill = 0)
    (hMaxDelta : Math.mulDiv64 (s.readU64 (o + 32)) (s.readU64 (o + 40)) BPS_DEN s = .ok maxDelta s1)
    (hKind :
      (s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.stopLoss ∧
        computeTriggerExecPrice (s.readU8 (orderPtrAt d j + OrdOff.makerIsBuy) != 0) (s.readU64 (o + 32))
          maxDelta (s.readU64 (orderPtrAt d j + OrdOff.limitPrice))
          (s.readU64 (orderPtrAt d j + OrdOff.paramA)) s1 = .ok execP s2) ∨
      (s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.takeProfit ∧
        computeTriggerExecPrice (s.readU8 (orderPtrAt d j + OrdOff.makerIsBuy) != 0) (s.readU64 (o + 32))
          maxDelta (s.readU64 (orderPtrAt d j + OrdOff.limitPrice))
          (s.readU64 (orderPtrAt d j + OrdOff.paramA)) s1 = .ok execP s2) ∨
      (s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.trailingStop ∧
        s.readU64 (orderPtrAt d j + OrdOff.triggerPrice) ≠ 0 ∧
        s.readU64 (orderPtrAt d j + OrdOff.paramA) ≠ 0 ∧
        ∃ trailDelta s1b,
          Math.mulDiv64Ceil (s.readU64 (orderPtrAt d j + OrdOff.triggerPrice))
            (s.readU64 (orderPtrAt d j + OrdOff.paramA)) BPS_DEN s1 = .ok trailDelta s1b ∧
          computeTriggerExecPrice (s.readU8 (orderPtrAt d j + OrdOff.makerIsBuy) != 0) (s.readU64 (o + 32))
            maxDelta (s.readU64 (orderPtrAt d j + OrdOff.limitPrice)) 0 s1b = .ok execP s2))
    (hExecPos : execP ≠ 0) (hExecMax : execP ≤ MAX_PRICE)
    (hBand : ((s.readU8 o = 1 ∨ s.readU8 o = 4) ∧ s.readU64 (o + 24) ≠ 0) ∨
      (if execP ≥ s.readU64 (o + 32) then execP - s.readU64 (o + 32) else s.readU64 (o + 32) - execP) ≤ maxDelta)
    (hLim : s.readU64 (o + 24) ≠ 0 →
      (((s.readU8 o != 1 && s.readU8 (o + 1) != 0) || (s.readU8 o == 1 && s.readU8 (o + 1) == 0)) = true →
        execP ≤ s.readU64 (o + 24)) ∧
      (((s.readU8 o != 1 && s.readU8 (o + 1) != 0) || (s.readU8 o == 1 && s.readU8 (o + 1) == 0)) = false →
        s.readU64 (o + 24) ≤ execP))
    (hQty : s.readU64 (o + 16) ≠ 0) (hOco : s2.readU8 (orderPtrAt d j + OrdOff.ocoLink) = OCO_NONE) :
    let rem := s.readU64 (orderPtrAt d j + OrdOff.remainingQty)
    let fillQty := if s.readU64 (o + 16) < rem then s.readU64 (o + 16) else rem
    ∃ t, tryFillOrderSlot d o q j now s = .ok true t ∧
      t.readU64 (orderPtrAt d j + OrdOff.remainingQty) = rem - fillQty ∧
      t.readU64 (d + q) = execP ∧ t.readU64 (d + q + 8) = fillQty := by
  dsimp only
  have hActB := beq_false_of_ne hAct
  have hMidB : (s.readU64 (orderPtrAt d j + OrdOff.marketId) != s.readU64 (o + 8)) = false := by simp [hMid]
  have hRemB := beq_false_of_ne hRem
  have hExpB : (s.readU64 (orderPtrAt d j + OrdOff.expirySlot) != 0 &&
      decide (now > s.readU64 (orderPtrAt d j + OrdOff.expirySlot))) = false := by
    rcases hExp with h0 | hle
    · simp [h0]
    · simp [UInt64.not_lt.mpr hle]
  have hOppB := beq_false_of_ne hOpp
  have hTrigB := bne_iff_ne.mpr hLatched
  have hRedB : ((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.reduceOnly != 0) &&
      (s.readU8 o != 1)) = false := by
    rcases hRed with h | h
    all_goals simp [h]
  have hPauseB : (((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.pauseOnRamp) != 0) &&
      ((s.readU8 (o + 2) &&& 3) != 0)) = false := by
    rcases hPause with h | h
    all_goals simp [h]
  have hPostB : ((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.postOnly) != 0) = false := by simp [hPost]
  have hFokB : ((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.fillOrKill) != 0) = false := by simp [hFok]
  have hExecB : (execP == 0 || decide (execP > MAX_PRICE)) = false := by
    simp [beq_false_of_ne hExecPos, UInt64.not_lt.mpr hExecMax]
  have hBandB : (!(((s.readU8 o == 1) || (s.readU8 o == 4)) && (s.readU64 (o + 24) != 0)) &&
      decide ((if execP ≥ s.readU64 (o + 32) then execP - s.readU64 (o + 32)
        else s.readU64 (o + 32) - execP) > maxDelta)) = false := by
    rcases hBand with ⟨h1 | h4, hnz⟩ | hle
    · simp [h1, bne_iff_ne.mpr hnz]
    · simp [h4, bne_iff_ne.mpr hnz]
    · simp [UInt64.not_lt.mpr hle]
  have hFillNz : ((if s.readU64 (o + 16) < s.readU64 (orderPtrAt d j + OrdOff.remainingQty)
      then s.readU64 (o + 16) else s.readU64 (orderPtrAt d j + OrdOff.remainingQty)) == 0) = false := by
    apply beq_false_of_ne
    split
    · exact hQty
    · exact hRem
  have ⟨hRemOut, hPOut, hQOut⟩ := postCommit_reads (d := d) (q := q) (j := j)
    (rem := s.readU64 (orderPtrAt d j + OrdOff.remainingQty))
    (fillQty := if s.readU64 (o + 16) < s.readU64 (orderPtrAt d j + OrdOff.remainingQty)
      then s.readU64 (o + 16) else s.readU64 (orderPtrAt d j + OrdOff.remainingQty))
    (execP := execP) (s2 := s2) hd hq hj
  refine ⟨_, ?_, hRemOut, hPOut, hQOut⟩
  unfold tryFillOrderSlot
  repeat' first
    | apply bind_load8
    | apply bind_load64
    | simp only [UInt64.add_zero, hActB, hMidB, hRemB, hExpB, hOppB, hRedB, hPauseB, Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok_iff]
  refine ⟨maxDelta, s1, hMaxDelta, ?_⟩
  simp only [hPostB, Bool.false_eq_true, ↓reduceIte]
  have hTail (ot : UInt8) (hnt : (ot == OrdType.twap) = false) :=
    latchedTail_ok (d := d) (q := q) (j := j) (now := now) (maxDelta := maxDelta)
      (execP := execP) (rem := s.readU64 (orderPtrAt d j + OrdOff.remainingQty))
      (maxQty := s.readU64 (o + 16)) (takerLim := s.readU64 (o + 24)) (markP := s.readU64 (o + 32))
      (mid := s.readU64 (o + 8)) (mode := s.readU8 o) (takerIsLong := s.readU8 (o + 1))
      (flags := s.readU8 (orderPtrAt d j + OrdOff.flags)) (otype := ot)
      (s2 := s2) hExecB hBandB hLim hFokB hFillNz hnt hOco
  rcases hKind with ⟨hT, hEx⟩ | ⟨hT, hEx⟩ | ⟨hT, hTr, hPa, td, s1b, hCeil, hEx⟩
  · simp only [hT, OrdType.stopLoss, OrdType.limit, hTrigB, beq_self_eq_true, Bool.false_eq_true,
      Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte]
    exact (bind_ok_iff ..).mpr ⟨execP, s2, hEx, hTail OrdType.stopLoss (by decide)⟩
  · simp only [hT, OrdType.takeProfit, OrdType.stopLoss, OrdType.limit, hTrigB, beq_self_eq_true, Bool.false_eq_true,
      Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte]
    exact (bind_ok_iff ..).mpr ⟨execP, s2, hEx, hTail OrdType.takeProfit (by decide)⟩
  · have hTrB : (s.readU64 (orderPtrAt d j + OrdOff.triggerPrice) == 0 ||
        s.readU64 (orderPtrAt d j + OrdOff.paramA) == 0) = false := by
      simp [beq_false_of_ne hTr, beq_false_of_ne hPa]
    simp only [hT, OrdType.trailingStop, OrdType.takeProfit, OrdType.stopLoss, OrdType.limit, hTrB, hTrigB,
      beq_self_eq_true, Bool.false_eq_true, Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte]
    exact (bind_ok_iff ..).mpr
      ⟨td, s1b, hCeil, (bind_ok_iff ..).mpr ⟨execP, s2, hEx, hTail OrdType.trailingStop (by decide)⟩⟩

end Percolator.Verify.AbstractCompanionLimitRetrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionLimitRetrace."
