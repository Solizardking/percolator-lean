import Percolator.Verify.TypedMarketBookT1Aux

/-!
# Per-Branch `DmpBookStep` Helpers for Ops 10, 13, 17 (Issue #146)

Proves `stack_bookStep`, `claim_tail_bookStep`, `settle_then_free_bookStep`, and
`clear_rest_bookStep` for `TypedMarketBookT1`.
-/

namespace Percolator.Verify.TypedMarketBookT1Helpers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 AgaveAuto TxCommitFrame TypedMarketSumsTransport TypedMarketSumsT1
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2 TypedMarketBookTransport3
open TypedMarketBookKernels1 TypedMarketBookKernels2 TypedMarketBookKernels3 TypedMarketBookT1Aux
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical

theorem stack_bookStep {d m p idx : Ptr} {mk : Pubkey} {s u t : SvmState}
    (pf : PFrame d m p) (mem : MemStackOr s u (fun _ => False))
    (step : DmpBookStep d m p mk idx u t) : DmpBookStep d m p mk idx s t := by
  have hd : Dex.read u d = Dex.read s d := Dex.read_eq_of_memStackOr pf.vd mem (fun _ _ => id)
  have hm : Market.read u m = Market.read s m := Market.read_eq_of_memStackOr pf.vm mem (fun _ _ => id)
  have hl (j : UInt64) (hj : j.toNat < 8) : Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl mem (fun _ _ => id)
  have hli := hl idx step.idxLt
  refine ⟨(ResidualDelta.of_reads hd hm).trans step.res, step.nextId.trans (congrArg Dex.nextMarketId hd),
    step.mid.trans (congrArg Market.marketId hm), fun hr => step.resolved (hm ▸ hr),
    step.idxLt, fun j hj hne => (step.otherLeg j hj hne).trans (hl j hj),
    fun hwf => step.legWf (hli ▸ hwf), hli ▸ hm ▸ step.legSlot, fun hwf => ?_, fun hwf => ?_,
    fun hwf => ?_, fun hwf => ?_⟩
  · rw [← hm, ← hli]
    exact step.deltaL (hli ▸ hwf)
  · rw [← hm, ← hli]
    exact step.deltaS (hli ▸ hwf)
  · rw [← hm, ← hli]
    exact step.deltaA (hli ▸ hwf)
  · rw [← hm, ← hli]
    exact step.deltaP (hli ▸ hwf)

private theorem eq_sub_of_not_gt {a b : UInt64} (h : ¬ b > 0) : a = a - b := by
  have hb : b = 0 := UInt64.toNat_inj.mp (by
    have h1 : ¬ (0 : UInt64).toNat < b.toNat := h
    rw [UInt64.toNat_zero] at h1 ⊢
    omega)
  rw [hb]
  exact (UInt64.sub_zero a).symm

theorem claim_tail_bookStep {d m p i : Ptr} {mk : Pubkey} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (pay pp : UInt64)
    (hSt : (Market.read s m).status = STATUS_RESOLVED)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hMkt : (Leg.read s (legPtrAt p i)).market = mk)
    (hMid : (Leg.read s (legPtrAt p i)).marketId = (Market.read s m).marketId)
    (hSide : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT)
    (hRaw : (Leg.read s (legPtrAt p i)).rawBasis = 0)
    (hPp : pp = (Leg.read s (legPtrAt p i)).posPnl)
    (hPayEq : pay.toNat = if (Market.read s m).resolvedDen = 0 ∨ pp = 0 then 0
      else pp.toNat * (Market.read s m).resolvedNum.toNat / (Market.read s m).resolvedDen.toNat)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) :
    DmpBookStep d m p mk i s t := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    bdn _ mid hf
    have fb := freeLegIfEmpty_book pf hi hf
    have sw := sweep_book pf h
    have hResPre : ResidualDelta s mid d m := by
      unfold ResidualDelta
      rw [fb.1, fb.2.1, c.rd, c.rm]
      u64_arith
    have hPayLe : pay.toNat ≤ (Market.read s m).realizedPool.toNat := by u64_arith
    have hPnlLe : pp.toNat ≤ (Market.read s m).totalPosPnl.toNat := by u64_arith
    have hResPost : ResolvedMktInv (Market.read s m) → ResolvedMktInv (Market.read t m) := fun hR => by
      have hMid := resolvedMktInv_after_claim hR hSt hPnlLe hPayEq hPayLe
      refine sw.2.2.2.2.2.2.2 ?_
      have hStM : (Market.read mid m).status = (Market.read s m).status := by rw [fb.2.1, c.rm]
      have hNumM : (Market.read mid m).resolvedNum = (Market.read s m).resolvedNum := by rw [fb.2.1, c.rm]
      have hDenM : (Market.read mid m).resolvedDen = (Market.read s m).resolvedDen := by rw [fb.2.1, c.rm]
      have hPoolM : (Market.read mid m).realizedPool = (Market.read s m).realizedPool - pay := by
        rw [fb.2.1, c.rm]
        try exact eq_sub_of_not_gt (by assumption)
      have hPnlM : (Market.read mid m).totalPosPnl = (Market.read s m).totalPosPnl - pp := by
        rw [fb.2.1, c.rm]
        try exact eq_sub_of_not_gt (by assumption)
      intro hStMid
      have hOut := hMid (hStM.symm.trans hStMid)
      dsimp only at hOut
      rw [show (Market.read mid m).oiLong = (Market.read s m).oiLong from by rw [fb.2.1, c.rm],
        show (Market.read mid m).oiShort = (Market.read s m).oiShort from by rw [fb.2.1, c.rm],
        show (Market.read mid m).rawBasisLong = (Market.read s m).rawBasisLong from by rw [fb.2.1, c.rm],
        show (Market.read mid m).rawBasisShort = (Market.read s m).rawBasisShort from by rw [fb.2.1, c.rm],
        show (Market.read mid m).activeLegs = (Market.read s m).activeLegs from by rw [fb.2.1, c.rm],
        hNumM, hDenM, hPoolM, hPnlM]
      exact hOut
    have hOthSwept : ∀ j : UInt64, j.toNat < 8 →
        Leg.read t (legPtrAt p j) = Leg.read mid (legPtrAt p j) := fun j hj => by
      have frS := (TypedTradeWire1.sweepResolvedDust_frame pf h).weaken fun _ hx =>
        hx.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
          (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
      exact Leg.read_eq_of_memStackOr (pf.leg hj).vl frS fun x hx hit =>
        hit.elim (fun h1 => not_inSpan_of_spansDisjoint (pf.leg hj).dl hx h1)
          (fun h2 => not_inSpan_of_spansDisjoint (pf.leg hj).ml hx h2)
    have hLegIdx : Leg.read t (legPtrAt p i) = Leg.read mid (legPtrAt p i) := hOthSwept i hi
    have hSlotFree := slot_contributions_free (mk := mk) fb.2.2.2.1
    have hPreHalf : LegWf (Leg.read s (legPtrAt p i)) → HalfLegWf (Leg.read _ (legPtrAt p i)) := fun hwf _ => by
      rw [c.rl]
      rcases hwf hAct with ⟨hs, _⟩ | ⟨_, _, hl0, _⟩
      · rcases hs with h1 | h2
        · exact absurd (hSide.symm.trans h1) (by decide)
        · exact absurd (hSide.symm.trans h2) (by decide)
      · exact Or.inr ⟨hSide, hRaw, hl0⟩
    have hLegMidZero : (Leg.read mid (legPtrAt p i)).active = 0 ∨
        ((Leg.read mid (legPtrAt p i)).market = mk ∧
          (Leg.read mid (legPtrAt p i)).marketId = (Market.read s m).marketId) := by
      rcases fb.2.2.2.1 with hEq | ⟨hZ, _⟩
      · rw [hEq, c.rl]
        exact Or.inr ⟨hMkt, hMid⟩
      · rw [hZ]
        exact Or.inl rfl
    refine ⟨hResPre.trans sw.1, sw.2.1.trans (by rw [fb.1, c.rd]),
      sw.2.2.1.trans (by rw [fb.2.1, c.rm]), hResPost, hi,
      fun j hj hne => (hOthSwept j hj).trans ((fb.2.2.1 j hj hne).trans (Ctx.other_leg pf hi hj hne.symm c)),
      fun hwf => hLegIdx ▸ fb.2.2.2.2 (hPreHalf hwf),
      Or.inr ⟨hAct, hMkt, hMid, hLegIdx ▸ hLegMidZero⟩, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · rw [sw.2.2.2.1, fb.2.1, c.rm, hLegIdx, hSlotFree.1, c.rl]
      simp [slotLong, hSide]
    · rw [sw.2.2.2.2.1, fb.2.1, c.rm, hLegIdx, hSlotFree.2.1, c.rl]
      simp [slotShort, hSide]
    · rw [sw.2.2.2.2.2.1, fb.2.1, c.rm, hLegIdx, hSlotFree.2.2.1, c.rl]
      simp [slotActive, hSide]
    · rw [sw.2.2.2.2.2.2.1, fb.2.1, c.rm, hLegIdx, hSlotFree.2.2.2, c.rl]
      simp only [slotPosPnl, hAct, hMkt, and_self, ne_eq, not_false_eq_true,
        ↓reduceIte, UInt64.toNat_zero, Nat.add_zero]
      rw [← hPp]
      u64_arith

theorem settle_then_free_bookStep {d m p i : Ptr} {mk : Pubkey} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s mid t : SvmState} {slot rr : UInt64} {ab : Bool} (room : StackRoom s 56)
    (hNotRes : (Market.read s m).status ≠ STATUS_RESOLVED)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hMkt : (Leg.read s (legPtrAt p i)).market = mk)
    (hMid : (Leg.read s (legPtrAt p i)).marketId = (Market.read s m).marketId)
    (hs : settleAndRefreshLeg d m p i slot ab s = .ok rr mid)
    (hf : freeLegIfEmpty p i mid = .ok () t) : DmpBookStep d m p mk i s t := by
  have sb := settleAndRefreshLeg_book pf hi room hs
  have fb := freeLegIfEmpty_book pf hi hf
  have hSf := slot_contributions_free (mk := mk) fb.2.2.2.1
  have hHalf : LegWf (Leg.read s (legPtrAt p i)) → HalfLegWf (Leg.read mid (legPtrAt p i)) := fun hwf _ => by
    rcases hwf hAct with ⟨hS, hR⟩ | ⟨hFl, hR0, _, _⟩
    · exact Or.inl ⟨sb.legSide ▸ hS, sb.legRaw ▸ hR⟩
    · exact Or.inr ⟨sb.legSide.trans hFl, sb.legRaw.trans hR0, sb.flatLock (Or.inl hFl)⟩
  have hMidSlot : (Leg.read t (legPtrAt p i)).active = 0 ∨
      ((Leg.read t (legPtrAt p i)).market = mk ∧
        (Leg.read t (legPtrAt p i)).marketId = (Market.read s m).marketId) := by
    rcases fb.2.2.2.1 with hEq | ⟨hZ, _⟩
    · rw [hEq]
      exact Or.inr ⟨sb.legMkt.trans hMkt, sb.legMid.trans hMid⟩
    · rw [hZ]
      exact Or.inl rfl
  have hActMid : (Leg.read mid (legPtrAt p i)).active ≠ 0 := sb.legAct ▸ hAct
  have hMktMid : (Leg.read mid (legPtrAt p i)).market = mk := sb.legMkt.trans hMkt
  refine ⟨sb.res.trans (ResidualDelta.of_reads fb.1 fb.2.1),
    (congrArg Dex.nextMarketId fb.1).trans sb.nextId, (congrArg Market.marketId fb.2.1).trans sb.mid,
    fun _ hSt => absurd (fb.2.1 ▸ hSt) (sb.notRes hNotRes), hi,
    fun j hj hne => (fb.2.2.1 j hj hne).trans (sb.otherLeg j hj hne),
    fun hwf => fb.2.2.2.2 (hHalf hwf), Or.inr ⟨hAct, hMkt, hMid, hMidSlot⟩, fun _ => ?_, fun _ => ?_,
    fun _ => ?_, fun _ => ?_⟩
  · rw [fb.2.1, sb.rawL, hSf.1]
    simp only [slotLong, sb.legAct, sb.legMkt, sb.legSide, sb.legRaw]
  · rw [fb.2.1, sb.rawS, hSf.2.1]
    simp only [slotShort, sb.legAct, sb.legMkt, sb.legSide, sb.legRaw]
  · rw [fb.2.1, sb.actL, hSf.2.2.1]
    simp only [slotActive, sb.legAct, sb.legMkt, sb.legSide]
  · rw [fb.2.1, hSf.2.2.2]
    simp only [slotPosPnl, hAct, hMkt, hActMid, hMktMid, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
    exact sb.pnl

theorem clear_rest_bookStep {d m p i : Ptr} {mk : Pubkey} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (hNotRes : (Market.read s m).status ≠ STATUS_RESOLVED)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hMkt : (Leg.read s (legPtrAt p i)).market = mk)
    (hMid : (Leg.read s (legPtrAt p i)).marketId = (Market.read s m).marketId)
    (hSide : (Leg.read s (legPtrAt p i)).side = side)
    (hRaw : (Leg.read s (legPtrAt p i)).rawBasis = raw)
    (hNeFl : side ≠ SIDE_FLAT)
    (h : o13Rest m p i slot raw side wd s = .ok () t) : DmpBookStep d m p mk i s t := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨long, h⟩ | ⟨long, h⟩
  all_goals
    obtain ⟨⟨⟩, mid, close, h⟩ := (bind_ok_iff ..).mp h
    have runC := (by simpa only [long, Bool.false_eq_true, ↓reduceIte] using close :
      (if side == SIDE_LONG then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
        Market.adlLongOff raw wd else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
        Market.adlShortOff raw wd) s = .ok () mid)
    have cb := closeSingleLegSide_book pf (side == SIDE_LONG) raw wd (room.mono (by decide)) runC
    have sr := StackStep.room_after room (closeSingleLegSide_frame pf (side == SIDE_LONG) raw wd
      (room.mono (by decide)) runC).2
    have f := pf.leg hi
    have c := (Ctx.init : Ctx mid mid d m p (legPtrAt p i) _ _ _ _)
    dsimp only at h
    stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from mid sp sp1
    stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
    sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
    bdn _ s4 hs
    have sy := syncLegMargins_book pf hi (by rwa [StackRoom, sp3, sp2, sp1]) hs
    have fb := freeLegIfEmpty_book pf hi h
    have hSf := slot_contributions_free (mk := mk) fb.2.2.2.1
    have hSubAL : (Market.read s3 m).activeLegs.toNat + 1 = (Market.read s m).activeLegs.toNat := by
      rw [c.rm]
      have hA := cb.2.2.2.2.1
      u64_arith
    have hHalf : HalfLegWf (Leg.read s4 (legPtrAt p i)) := fun _ =>
      Or.inr ⟨sy.legSide.trans (by rw [c.rl]), sy.legRaw.trans (by rw [c.rl]), sy.flatLock (Or.inl (by rw [c.rl]))⟩
    have hSlotT : (Leg.read t (legPtrAt p i)).active = 0 ∨
        ((Leg.read t (legPtrAt p i)).market = mk ∧
          (Leg.read t (legPtrAt p i)).marketId = (Market.read s m).marketId) := by
      rcases fb.2.2.2.1 with hEq | ⟨hZ, _⟩
      · rw [hEq]
        exact Or.inr ⟨sy.legMkt.trans ((congrArg Leg.market c.rl).trans
            ((congrArg Leg.market (cb.2.2.2.2.2.2.2.2 i hi)).trans hMkt)),
          sy.legMid.trans ((congrArg Leg.marketId c.rl).trans
            ((congrArg Leg.marketId (cb.2.2.2.2.2.2.2.2 i hi)).trans hMid))⟩
      · rw [hZ]
        exact Or.inl rfl
    have hRes1 : ResidualDelta s mid d m := by
      unfold ResidualDelta
      rw [cb.1, cb.2.2.2.1]
    have hRes2 : ResidualDelta mid s3 d m := by
      unfold ResidualDelta
      rw [c.rd, c.rm]
    have hNotRes3 : (Market.read s3 m).status ≠ STATUS_RESOLVED := by
      rw [c.rm, cb.2.2.1]
      exact hNotRes
    have hSide4 : (Leg.read s4 (legPtrAt p i)).side = SIDE_FLAT := sy.legSide.trans (congrArg Leg.side c.rl)
    have hAct4 : (Leg.read s4 (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active := by
      rw [sy.legAct, c.rl, cb.2.2.2.2.2.2.2.2 i hi]
    have hMkt4 : (Leg.read s4 (legPtrAt p i)).market = mk :=
      sy.legMkt.trans ((congrArg Leg.market c.rl).trans ((congrArg Leg.market (cb.2.2.2.2.2.2.2.2 i hi)).trans hMkt))
    refine ⟨hRes1.trans (hRes2.trans (sy.res.trans (ResidualDelta.of_reads fb.1 fb.2.1))),
      (congrArg Dex.nextMarketId fb.1).trans (sy.nextId.trans ((congrArg Dex.nextMarketId c.rd).trans
        (congrArg Dex.nextMarketId cb.1))),
      (congrArg Market.marketId fb.2.1).trans (sy.mid.trans ((congrArg Market.marketId c.rm).trans cb.2.1)),
      fun _ hSt => absurd (fb.2.1 ▸ hSt) (sy.notRes hNotRes3), hi,
      fun j hj hne => (fb.2.2.1 j hj hne).trans
        ((sy.otherLeg j hj hne).trans ((Ctx.other_leg pf hi hj hne.symm c).trans (cb.2.2.2.2.2.2.2.2 j hj))),
      fun _ => fb.2.2.2.2 hHalf, Or.inr ⟨hAct, hMkt, hMid, hSlotT⟩, fun _ => ?_, fun hwf => ?_,
      fun _ => ?_, fun _ => ?_⟩
    · rw [fb.2.1, sy.rawL, c.rm, hSf.1]
      simp only [slotLong, hSide4, show (SIDE_FLAT = SIDE_LONG) ↔ False from by decide, and_false, ↓reduceIte,
        Nat.add_zero, hAct, hMkt, hSide, hRaw, ne_eq, not_false_eq_true, true_and]
      have hL := cb.2.2.2.2.2.2.1
      by_cases hsl : side = SIDE_LONG
      · simp only [hsl, beq_self_eq_true, ↓reduceIte] at hL ⊢
        exact hL
      · simp only [hsl, beq_false_of_ne hsl, Bool.false_eq_true, ↓reduceIte] at hL ⊢
        exact hL
    · rw [fb.2.1, sy.rawS, c.rm, hSf.2.1]
      simp only [slotShort, hSide4, show (SIDE_FLAT = SIDE_SHORT) ↔ False from by decide, and_false, ↓reduceIte,
        Nat.add_zero, hAct, hMkt, hSide, hRaw, ne_eq, not_false_eq_true, true_and]
      have hS := cb.2.2.2.2.2.2.2.1
      have hLS : side = SIDE_LONG ∨ side = SIDE_SHORT := by
        rcases hwf hAct with ⟨hOrb, _⟩ | ⟨hFl, _⟩
        · rwa [hSide] at hOrb
        · exact absurd (hSide.symm.trans hFl) hNeFl
      rcases hLS with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte, show (SIDE_LONG = SIDE_SHORT) ↔ False from by decide] at hS ⊢
        exact hS
      · simp only [show (SIDE_SHORT == SIDE_LONG) = false from by decide, Bool.false_eq_true, ↓reduceIte] at hS ⊢
        exact hS
    · rw [fb.2.1, sy.actL, hSf.2.2.1]
      simp only [slotActive, hSide4, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Nat.add_zero,
        hAct, hMkt, hSide, hNeFl, not_false_eq_true, and_self]
      exact hSubAL
    · rw [fb.2.1, hSf.2.2.2]
      have hP := sy.pnl
      rw [c.rm, c.rl, cb.2.2.2.2.2.1, cb.2.2.2.2.2.2.2.2 i hi] at hP
      simp only [slotPosPnl, hAct, hMkt, hAct4 ▸ hAct, hMkt4, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
      exact hP

end Percolator.Verify.TypedMarketBookT1Helpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT1Helpers."
