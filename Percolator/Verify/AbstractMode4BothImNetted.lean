import Percolator.Verify.AbstractMode4BothImModes

/-! `nettedRem2`, `nettedBilateralClose`, `NettedBothImEnforced`, `tradeNettedCore_bothIm`, and flip corollary. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractMode4BothImNetted
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core.Kernels Specs
open TypedTradeWire3 TypedOpenStepTradeMode0Helpers TypedOpenStepTradeNetHelpers
open Percolator.Verify.AbstractMode4BothImCore Percolator.Verify.AbstractMode4BothImModes

/-- Exact residual quantity `rem2` reaching mode 0 in `tradeNettedCore`. -/
def nettedRem2 (qty closeB closeS remS remB : UInt64) : UInt64 :=
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  let rem1 := qty - cBoth
  let cHo := if remS > 0 then (if rem1 < remS then rem1 else remS)
             else if remB > 0 then (if rem1 < remB then rem1 else remB) else 0
  rem1 - cHo
/-- Exact bilateral-close phase (Step 1) of `tradeNettedCore`, binding `s3` deterministically. -/
def nettedBilateralClose (d m pBuyer pSeller args : Ptr) (cBoth : UInt64) (pre : SvmState) : SolanaM Unit := do
  let subArgs ← stackAlloc TradeArgs.size
  TradeArgs.set_mktKey subArgs (pre.readU64 (args + TradeArgs.mktKeyOff))
  TradeArgs.set_execPrice subArgs (pre.readU64 (args + TradeArgs.execPriceOff))
  TradeArgs.set_freshCtx subArgs (pre.readU64 (args + TradeArgs.freshCtxOff))
  if cBoth > 0 then
    TradeArgs.set_mode subArgs 1
    TradeArgs.set_allowWideClose subArgs (pre.readU8 (args + TradeArgs.allowWideCloseOff))
    TradeArgs.set_qty subArgs cBoth
    tradeCore d m pSeller pBuyer subArgs
private theorem nbc_prefix {d m pBuyer pSeller args subArgs : Ptr} {cBoth : UInt64} {pre s₂ s₃ s₄ s₅ s₆ t : SvmState}
    (hAlloc : stackAlloc TradeArgs.size s₂ = .ok subArgs s₃)
    (hs₄ : s₄ = s₃.writeU64 (subArgs + TradeArgs.mktKeyOff) (pre.readU64 (args + TradeArgs.mktKeyOff)))
    (hs₅ : s₅ = s₄.writeU64 (subArgs + TradeArgs.execPriceOff) (pre.readU64 (args + TradeArgs.execPriceOff)))
    (hs₆ : s₆ = s₅.writeU64 (subArgs + TradeArgs.freshCtxOff) (pre.readU64 (args + TradeArgs.freshCtxOff)))
    (hTail : (if cBoth > 0 then do
        TradeArgs.set_mode subArgs 1
        TradeArgs.set_allowWideClose subArgs (pre.readU8 (args + TradeArgs.allowWideCloseOff))
        TradeArgs.set_qty subArgs cBoth
        tradeCore d m pSeller pBuyer subArgs else pure ()) s₆ = .ok () t) :
    nettedBilateralClose d m pBuyer pSeller args cBoth pre s₂ = .ok () t := by
  subst hs₄ hs₅ hs₆
  exact (bind_ok_iff ..).mpr ⟨subArgs, s₃, hAlloc, (bind_ok_iff ..).mpr ⟨(), _, rfl,
    (bind_ok_iff ..).mpr ⟨(), _, rfl, (bind_ok_iff ..).mpr ⟨(), _, rfl, hTail⟩⟩⟩⟩
theorem nettedBilateralClose_pos {d m pBuyer pSeller args subArgs : Ptr} {cBoth : UInt64}
    {pre s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s3 : SvmState} (hcPos : cBoth > 0)
    (hAlloc : stackAlloc TradeArgs.size s₂ = .ok subArgs s₃)
    (hs₄ : s₄ = s₃.writeU64 (subArgs + TradeArgs.mktKeyOff) (pre.readU64 (args + TradeArgs.mktKeyOff)))
    (hs₅ : s₅ = s₄.writeU64 (subArgs + TradeArgs.execPriceOff) (pre.readU64 (args + TradeArgs.execPriceOff)))
    (hs₆ : s₆ = s₅.writeU64 (subArgs + TradeArgs.freshCtxOff) (pre.readU64 (args + TradeArgs.freshCtxOff)))
    (hs₇ : s₇ = s₆.writeU8 (subArgs + TradeArgs.modeOff) 1)
    (hs₈ : s₈ = s₇.writeU8 (subArgs + TradeArgs.allowWideCloseOff) (pre.readU8 (args + TradeArgs.allowWideCloseOff)))
    (hs₉ : s₉ = s₈.writeU64 (subArgs + TradeArgs.qtyOff) cBoth)
    (hPos : tradeCore d m pSeller pBuyer subArgs s₉ = .ok () s3) :
    nettedBilateralClose d m pBuyer pSeller args cBoth pre s₂ = .ok () s3 := by
  subst hs₇ hs₈ hs₉
  refine nbc_prefix hAlloc hs₄ hs₅ hs₆ ?_
  rw [ite_eq_left hcPos]
  exact (bind_ok_iff ..).mpr ⟨(), _, rfl, (bind_ok_iff ..).mpr ⟨(), _, rfl, (bind_ok_iff ..).mpr ⟨(), _, rfl, hPos⟩⟩⟩
theorem nettedBilateralClose_zero {d m pBuyer pSeller args subArgs : Ptr} {cBoth : UInt64}
    {pre s₂ s₃ s₄ s₅ s₆ : SvmState} (hcZ : ¬ (cBoth > 0)) (hAlloc : stackAlloc TradeArgs.size s₂ = .ok subArgs s₃)
    (hs₄ : s₄ = s₃.writeU64 (subArgs + TradeArgs.mktKeyOff) (pre.readU64 (args + TradeArgs.mktKeyOff)))
    (hs₅ : s₅ = s₄.writeU64 (subArgs + TradeArgs.execPriceOff) (pre.readU64 (args + TradeArgs.execPriceOff)))
    (hs₆ : s₆ = s₅.writeU64 (subArgs + TradeArgs.freshCtxOff) (pre.readU64 (args + TradeArgs.freshCtxOff))) :
    nettedBilateralClose d m pBuyer pSeller args cBoth pre s₂ = .ok () s₆ := by
  refine nbc_prefix hAlloc hs₄ hs₅ hs₆ ?_
  rw [ite_eq_right hcZ]
  rfl

/-- Exact phase-resolved IM enforcement for `tradeNettedCore` (`mode = 4`, Issue #159). -/
def NettedBothImEnforced (d m pBuyer pSeller args : Ptr) (pre post : SvmState) : Prop :=
  ∃ (closeB closeS : UInt64) (sB sS s3 : SvmState),
    let mid := (Market.read pre m).marketId
    let qty := pre.readU64 (args + TradeArgs.qtyOff)
    legCloseCapU64 m pBuyer mid SIDE_SHORT pre = .ok closeB sB ∧
    legCloseCapU64 m pSeller mid SIDE_LONG sB = .ok closeS sS ∧
    let cBoth := if qty < (if closeB < closeS then closeB else closeS) then qty
                 else (if closeB < closeS then closeB else closeS)
    nettedBilateralClose d m pBuyer pSeller args cBoth pre sS = .ok () s3 ∧
    ((cBoth = qty ∧ s3 = post ∧ LegNonIncreasing pre post pBuyer ∧ LegNonIncreasing pre post pSeller) ∨
     (cBoth < qty ∧ ∃ (remS remB : UInt64) (sRS sRB : SvmState),
        legCloseCapU64 m pSeller mid SIDE_LONG s3 = .ok remS sRS ∧
        legCloseCapU64 m pBuyer mid SIDE_SHORT sRS = .ok remB sRB ∧
        let rem2 := nettedRem2 qty closeB closeS remS remB
        (0 < rem2 → PortImOk post pBuyer pre.slot ∧ PortImOk post pSeller pre.slot) ∧
        (rem2 = 0 → remS > 0 → PortImOk post pBuyer pre.slot ∧ LegNonIncreasing pre post pSeller) ∧
        (rem2 = 0 → remS = 0 → remB > 0 → PortImOk post pSeller pre.slot ∧ LegNonIncreasing pre post pBuyer) ∧
        (rem2 = 0 → remS > 0 ∨ remB > 0)))
private theorem rem2_elim {P : Prop} {q cB cS rS rB : UInt64} (hPos : 0 < nettedRem2 q cB cS rS rB → P)
    (hS : nettedRem2 q cB cS rS rB = 0 → rS > 0 → P) (hB : nettedRem2 q cB cS rS rB = 0 → rS = 0 → rB > 0 → P)
    (hOr : nettedRem2 q cB cS rS rB = 0 → rS > 0 ∨ rB > 0) : P := by
  by_cases hZ : nettedRem2 q cB cS rS rB = 0
  · exact (hOr hZ).elim (hS hZ) fun hBp => if h0 : rS = 0 then hB hZ h0 hBp else hS hZ (UInt64.pos_iff_ne_zero.mpr h0)
  · exact hPos (UInt64.pos_iff_ne_zero.mpr hZ)
private theorem NettedBothImEnforced.resolve {d m pBuyer pSeller args : Ptr} {pre post : SvmState}
    (h : NettedBothImEnforced d m pBuyer pSeller args pre post) :
    ((PortImOk post pBuyer pre.slot ∧ PortImOk post pSeller pre.slot) ∨
      (PortImOk post pBuyer pre.slot ∧ LegNonIncreasing pre post pSeller) ∨
      (PortImOk post pSeller pre.slot ∧ LegNonIncreasing pre post pBuyer)) ∨
    (LegNonIncreasing pre post pBuyer ∧ LegNonIncreasing pre post pSeller) :=
  let ⟨_, _, _, _, _, _, _, _, hC⟩ := h
  hC.elim (fun hc => Or.inr ⟨hc.2.2.1, hc.2.2.2⟩) fun ⟨_, _, _, _, _, _, _, hPos, hM2, hM3, hOr⟩ =>
    Or.inl (rem2_elim (Or.inl ∘ hPos) (fun z p => Or.inr (Or.inl (hM2 z p)))
      (fun z h0 p => Or.inr (Or.inr (hM3 z h0 p))) hOr)
theorem NettedBothImEnforced.toNettedOpenImEnforced {d m pBuyer pSeller args : Ptr} {pre post : SvmState}
    (h : NettedBothImEnforced d m pBuyer pSeller args pre post) : NettedOpenImEnforced m pBuyer pSeller args pre post :=
  let ⟨cB, cS, sB, sS, _, hB, hS, _, hC⟩ := h
  ⟨cB, cS, sB, sS, hB, hS, hC.imp And.left fun ⟨hLt, _, _, _, _, _, _, hPos, hM2, hM3, hOr⟩ =>
    ⟨hLt, rem2_elim (fun p => Or.inl (hPos p).1) (fun z p => Or.inl (hM2 z p).1)
      (fun z h0 p => Or.inr (hM3 z h0 p).1) hOr⟩⟩
theorem NettedBothImEnforced.buyer_im_of_not_nonInc {d m pBuyer pSeller args : Ptr} {pre post : SvmState}
    (h : NettedBothImEnforced d m pBuyer pSeller args pre post) (hNot : ¬ LegNonIncreasing pre post pBuyer) :
    PortImOk post pBuyer pre.slot :=
  h.resolve.elim (fun h1 => h1.elim And.left fun h2 => h2.elim And.left fun h3 => absurd h3.2 hNot)
    fun h4 => absurd h4.1 hNot
theorem NettedBothImEnforced.seller_im_of_not_nonInc {d m pBuyer pSeller args : Ptr} {pre post : SvmState}
    (h : NettedBothImEnforced d m pBuyer pSeller args pre post) (hNot : ¬ LegNonIncreasing pre post pSeller) :
    PortImOk post pSeller pre.slot :=
  h.resolve.elim (fun h1 => h1.elim And.right fun h2 => h2.elim (fun h3 => absurd h3.2 hNot) And.left)
    fun h4 => absurd h4.2 hNot
theorem NettedBothImEnforced.buyer_im_of_flip_or_grow {d m pBuyer pSeller args : Ptr} {pre post : SvmState}
    (h : NettedBothImEnforced d m pBuyer pSeller args pre post) {j : UInt64} (hj : j.toNat < 8)
    (hOpen : (Leg.read post (legPtrAt pBuyer j)).active ≠ 0 ∧ (Leg.read post (legPtrAt pBuyer j)).side ≠ SIDE_FLAT)
    (hChg : (Leg.read pre (legPtrAt pBuyer j)).active = 0 ∨
      (Leg.read post (legPtrAt pBuyer j)).side ≠ (Leg.read pre (legPtrAt pBuyer j)).side ∨
      (Leg.read pre (legPtrAt pBuyer j)).rawBasis < (Leg.read post (legPtrAt pBuyer j)).rawBasis) :
    PortImOk post pBuyer pre.slot := h.buyer_im_of_not_nonInc (LegNonIncreasing.not_of_flip_or_grow hj hOpen hChg)
theorem NettedBothImEnforced.seller_im_of_flip_or_grow {d m pBuyer pSeller args : Ptr} {pre post : SvmState}
    (h : NettedBothImEnforced d m pBuyer pSeller args pre post) {j : UInt64} (hj : j.toNat < 8)
    (hOpen : (Leg.read post (legPtrAt pSeller j)).active ≠ 0 ∧ (Leg.read post (legPtrAt pSeller j)).side ≠ SIDE_FLAT)
    (hChg : (Leg.read pre (legPtrAt pSeller j)).active = 0 ∨
      (Leg.read post (legPtrAt pSeller j)).side ≠ (Leg.read pre (legPtrAt pSeller j)).side ∨
      (Leg.read pre (legPtrAt pSeller j)).rawBasis < (Leg.read post (legPtrAt pSeller j)).rawBasis) :
    PortImOk post pSeller pre.slot := h.seller_im_of_not_nonInc (LegNonIncreasing.not_of_flip_or_grow hj hOpen hChg)

private theorem handoff_step {d m pT pF : Ptr} (qf : QuadFrame d m pT pF) {sub : Ptr} {md : UInt8}
    {q : UInt64} {s0 s s' : SvmState} {k : Unit → SolanaM Unit} (hMdValid : md = 2 ∨ md = 3)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLe : s.stackSp.toNat ≤ s0.stackSp.toNat) (hRm : StackRoom s 2240) (hSl : s.slot = s0.slot)
    (hNi : LegNonIncreasing s0 s pT)
    (h : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore d m pT pF sub >>= k) s = .ok () s') :
    ∃ s4, StackRoom s4 1184 ∧ s4.stackSp.toNat ≤ s0.stackSp.toNat ∧ s4.slot = s0.slot ∧
      k () s4 = .ok () s' ∧ PortImOk s4 pF s0.slot ∧ LegNonIncreasing s0 s4 pT := by
  obtain ⟨u2, s4, hK, hC, hMd, hSpU, hSlU, hLTU, _⟩ := sub_store_mode_qty qf hSub hHi hLe h
  have hRmU := StackRoom.of_sp_eq hRm hSpU
  obtain ⟨hIm, hNiT, hStk, hSl4⟩ := tradeCore_mode23_im_nonInc qf (hRmU.mono (by decide)) (hMd ▸ hMdValid) hC
  exact ⟨s4, hStk.room_after (need := 1184) hRmU, Nat.le_trans hStk.2 (hSpU ▸ hLe),
    hSl4.trans (hSlU.trans hSl), hK, hSl ▸ hSlU ▸ hIm, (hNi.trans (LegNonIncreasing.of_legs_eq hLTU)).trans hNiT⟩
private theorem cBoth_split {qty minCS : UInt64} :
    let cBoth := if qty < minCS then qty else minCS
    (qty - cBoth > 0 → cBoth < qty) ∧ (¬ (qty - cBoth > 0) → cBoth = qty) := by
  intro cBoth
  by_cases h : qty < minCS
  · exact ⟨fun hp => absurd (by simpa only [cBoth, ite_eq_left h, UInt64.sub_self] using hp) (by decide),
      fun _ => ite_eq_left h⟩
  · have hLe := Nat.le_of_not_lt fun h1 => h (UInt64.lt_iff_toNat_lt.mpr h1)
    rw [show cBoth = minCS from ite_eq_right h]
    refine ⟨fun hp => UInt64.lt_iff_toNat_lt.mpr ?_, fun hn => UInt64.toNat_inj.mp ?_⟩
    · have hSp := UInt64.lt_iff_toNat_lt.mp hp
      rw [u64_sub_toNat_noWrap hLe] at hSp
      omega
    · have hNp : ¬ (0 < (qty - minCS).toNat) := fun h1 => hn (UInt64.lt_iff_toNat_lt.mpr h1)
      rw [u64_sub_toNat_noWrap hLe] at hNp
      omega

/-- **Exact strengthened mode-4 IM theorem** on compiled `tradeNettedCore` (Issue #159). -/
theorem tradeNettedCore_bothIm {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pBuyer pSeller)
    {s s' : SvmState} (hSp : StackRoom s 3368) (h : tradeNettedCore d m pBuyer pSeller args s = .ok () s') :
    NettedBothImEnforced d m pBuyer pSeller args s s' := by
  have hHi := hSp.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCloseCapU64_fr]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have hQ0 := MemBelowBoundOr.quad_unchanged qf hHi (show SymExec.MemBelowSpOr s s₆ (fun _ => False) by svm_frame_close)
  have hRm6 := hstack.room_after (need := 3312) (hSp.mono (by omega))
  have hSp6Le := hstack.2
  let qty := s.readU64 (args + TradeArgs.qtyOff)
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSubEq : s₂.stackSp - 40 = subArgs := UInt64.toNat_inj.mp (by
    rw [u64_sub_toNat_noWrap (by omega)]
    omega)
  have hAllocOk : stackAlloc TradeArgs.size s₂ = .ok subArgs s₃ := by
    simp only [stackAlloc, rawStackAlloc, hA, hSubEq, hs₃, SymExec.withStackSp]
  obtain ⟨s3, hStep1, hRm3, hSp3Le, hSl3, hNiB3, hNiS3, h⟩ : ∃ s3,
      nettedBilateralClose d m pBuyer pSeller args cBoth s s₂ = .ok () s3 ∧
      StackRoom s3 2256 ∧ s3.stackSp.toNat ≤ s.stackSp.toNat ∧ s3.slot = s.slot ∧
      LegNonIncreasing s s3 pBuyer ∧ LegNonIncreasing s s3 pSeller ∧ (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨hcPos, h⟩ | ⟨hcZ, h⟩
    · svm_symexec h 3
      have hMd : s₉.readU8 (subArgs + TradeArgs.modeOff) = 1 := by svm_frame_close
      have hQ1 := MemBelowBoundOr.quad_unchanged qf hHi
        (show SymExec.MemBelowSpOr s s₉ (fun _ => False) by svm_frame_close)
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have hLo0 := hSp.1
      have hSt1 := hstack.1
      have hSt2 := hstack.2
      have hRm9 : StackRoom s₉ 3312 := ⟨by omega, by omega⟩
      obtain ⟨hNiS, hNiB, hStk, hSl⟩ := tradeCore_mode1_nonInc qf.swap (hRm9.mono (by omega)) hMd hPos
      exact ⟨s3, nettedBilateralClose_pos hcPos hAllocOk hs₄ hs₅ hs₆ hs₇ hs₈ hs₉ hPos,
        hStk.room_after (need := 2256) (hRm9.mono (by omega)), Nat.le_trans hStk.2 hSt2,
        hSl.trans hframe.slotEq, (LegNonIncreasing.of_legs_eq hQ1.2.2.2.2.1).trans hNiB,
        (LegNonIncreasing.of_legs_eq hQ1.2.2.2.2.2.1).trans hNiS, h⟩
    · exact ⟨s₆, nettedBilateralClose_zero hcZ hAllocOk hs₄ hs₅ hs₆, hRm6.mono (by omega), hSp6Le,
        hframe.slotEq, LegNonIncreasing.of_legs_eq hQ0.2.2.2.2.1, LegNonIncreasing.of_legs_eq hQ0.2.2.2.2.2.1, h⟩
  let rem1 := qty - cBoth
  let tailProg : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do
      TradeArgs.set_mode subArgs 0
      TradeArgs.set_qty subArgs rem2
      tradeCore d m pBuyer pSeller subArgs
    else pure ()
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨hr1Pos, h⟩ | ⟨hr1Z, h⟩
  · have hcLt : cBoth < qty := cBoth_split.1 hr1Pos
    have hR3 := hRm3.mono (by decide : 16 ≤ 2256)
    svm_symexec h 2 using [legCloseCapU64_fr]
    have hQ3b := MemBelowBoundOr.quad_unchanged qf hRm3.2 hframe.mem
    have hRm3b := hstack.room_after (need := 2240) (hRm3.mono (by omega))
    have hSl3b := hframe.slotEq.trans hSl3
    have hLe3b := Nat.le_trans hstack.2 hSp3Le
    let rem2 := nettedRem2 qty closeB closeS remS remB
    have hTail : ∃ s4, StackRoom s4 1184 ∧ s4.stackSp.toNat ≤ s.stackSp.toNat ∧ s4.slot = s.slot ∧
        tailProg rem2 s4 = .ok () s' ∧
        (rem2 = 0 → remS > 0 → PortImOk s4 pBuyer s.slot ∧ LegNonIncreasing s s4 pSeller) ∧
        (rem2 = 0 → remS = 0 → remB > 0 → PortImOk s4 pSeller s.slot ∧ LegNonIncreasing s s4 pBuyer) ∧
        (rem2 = 0 → remS > 0 ∨ remB > 0) := by
      rcases TypedTradeAndLiqSpecs.ifRun h with ⟨hRS, h⟩ | ⟨hRS, h⟩
      · obtain ⟨s4, hRm4, hLe4, hSl4, hK, hImB, hNiS⟩ := handoff_step qf.swap (Or.inl rfl) hSub hHi hLe3b hRm3b
          hSl3b (hNiS3.trans (LegNonIncreasing.of_legs_eq hQ3b.2.2.2.2.2.1)) h
        have hEqR : rem2 = rem1 - (if rem1 < remS then rem1 else remS) := by
          simp only [rem2, nettedRem2, minCS, cBoth, rem1, ite_eq_left hRS]
        exact ⟨s4, hRm4, hLe4, hSl4, hEqR ▸ hK,
          fun _ _ => ⟨hImB, hNiS⟩, fun _ h0 _ => absurd (h0 ▸ hRS) (by decide), fun _ => Or.inl hRS⟩
      · rcases TypedTradeAndLiqSpecs.ifRun h with ⟨hRB, h⟩ | ⟨hRB, h⟩
        · obtain ⟨s4, hRm4, hLe4, hSl4, hK, hImS, hNiB⟩ := handoff_step qf (Or.inr rfl) hSub hHi hLe3b hRm3b
            hSl3b (hNiB3.trans (LegNonIncreasing.of_legs_eq hQ3b.2.2.2.2.1)) h
          have hEqR : rem2 = rem1 - (if rem1 < remB then rem1 else remB) := by
            simp only [rem2, nettedRem2, minCS, cBoth, rem1, ite_eq_right hRS, ite_eq_left hRB]
          exact ⟨s4, hRm4, hLe4, hSl4, hEqR ▸ hK,
            fun _ hP => absurd hP hRS, fun _ _ _ => ⟨hImS, hNiB⟩, fun _ => Or.inr hRB⟩
        · have hEqR : rem2 = rem1 := by
            simp only [rem2, nettedRem2, minCS, cBoth, rem1, ite_eq_right hRS, ite_eq_right hRB, UInt64.sub_zero]
          have hNe0 : rem2 ≠ 0 := hEqR ▸ UInt64.pos_iff_ne_zero.mp hr1Pos
          exact ⟨s3₂, hRm3b.mono (by omega), hLe3b, hSl3b, hEqR ▸ h,
            fun hZ => absurd hZ hNe0, fun hZ => absurd hZ hNe0, fun hZ => absurd hZ hNe0⟩
    obtain ⟨s4, hRm4, hLe4, hSl4, hTailRun, hM2, hM3, hOr⟩ := hTail
    have hTail0 : rem2 = 0 → s' = s4 := fun hZ => by
      dsimp only [tailProg] at hTailRun
      rw [ite_eq_right (show ¬ (rem2 > 0) by
        rw [hZ]
        decide)] at hTailRun
      exact ((pure_ok_iff ..).mp hTailRun).2
    refine ⟨closeB, closeS, s₁, s₂, s3, hlegCloseCapU64, hlegCloseCapU64_1, hStep1,
      Or.inr ⟨hcLt, remS, remB, s3₁, s3₂, hlegCloseCapU64_2, hlegCloseCapU64_3, ?_,
        fun hZ hRS => hTail0 hZ ▸ hM2 hZ hRS, fun hZ hRS0 hRB => hTail0 hZ ▸ hM3 hZ hRS0 hRB, hOr⟩⟩
    intro hPos2
    dsimp only [tailProg] at hTailRun
    rw [ite_eq_left hPos2] at hTailRun
    obtain ⟨_, s5, hK, hC, hMd, hSpU, hSlU, _, _⟩ :=
      sub_store_mode_qty (k := pure) qf hSub hHi hLe4 (by simpa only [bind_pure] using hTailRun)
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hK
    obtain ⟨hImB, hImS, _⟩ := tradeCore_mode0_im qf (StackRoom.of_sp_eq (hRm4.mono (by decide)) hSpU) hMd hC
    exact ⟨hSl4 ▸ hSlU ▸ hImB, hSl4 ▸ hSlU ▸ hImS⟩
  · have hcEq : cBoth = qty := cBoth_split.2 hr1Z
    dsimp only at h
    rw [ite_eq_right hr1Z] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨closeB, closeS, s₁, s₂, s', hlegCloseCapU64, hlegCloseCapU64_1, hStep1,
      Or.inl ⟨hcEq, rfl, hNiB3, hNiS3⟩⟩

/-- Direct flip/increase corollary on compiled `tradeNettedCore` (Issue #159). -/
theorem tradeNettedCore_flip_or_grow_im {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pBuyer pSeller)
    {s s' : SvmState} (hSp : StackRoom s 3368) (h : tradeNettedCore d m pBuyer pSeller args s = .ok () s') :
    (∀ j : UInt64, j.toNat < 8 → (Leg.read s' (legPtrAt pBuyer j)).active ≠ 0 →
      (Leg.read s' (legPtrAt pBuyer j)).side ≠ SIDE_FLAT → ((Leg.read s (legPtrAt pBuyer j)).active = 0 ∨
        (Leg.read s' (legPtrAt pBuyer j)).side ≠ (Leg.read s (legPtrAt pBuyer j)).side ∨
        (Leg.read s (legPtrAt pBuyer j)).rawBasis < (Leg.read s' (legPtrAt pBuyer j)).rawBasis) →
      PortImOk s' pBuyer s.slot) ∧
    (∀ j : UInt64, j.toNat < 8 → (Leg.read s' (legPtrAt pSeller j)).active ≠ 0 →
      (Leg.read s' (legPtrAt pSeller j)).side ≠ SIDE_FLAT → ((Leg.read s (legPtrAt pSeller j)).active = 0 ∨
        (Leg.read s' (legPtrAt pSeller j)).side ≠ (Leg.read s (legPtrAt pSeller j)).side ∨
        (Leg.read s (legPtrAt pSeller j)).rawBasis < (Leg.read s' (legPtrAt pSeller j)).rawBasis) →
      PortImOk s' pSeller s.slot) :=
  let hBoth := tradeNettedCore_bothIm qf hSp h
  ⟨fun _ hj hA hS hChg => hBoth.buyer_im_of_flip_or_grow hj ⟨hA, hS⟩ hChg,
    fun _ hj hA hS hChg => hBoth.seller_im_of_flip_or_grow hj ⟨hA, hS⟩ hChg⟩
end Percolator.Verify.AbstractMode4BothImNetted
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMode4BothImNetted."
