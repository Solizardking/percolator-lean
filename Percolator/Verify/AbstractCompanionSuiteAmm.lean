import Percolator.Verify.AbstractCompanionSuiteLimit

/-!
# Oracle AMM companion: exact quote clamp
-/

namespace Percolator.Verify.AbstractCompanionSuite

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.SvmPeel LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathAuto
open LeanSVM.Math LeanSVM.Verify.MathSpecs

local macro "step " h:ident " with " v:rcasesPat st:rcasesPat hr:rcasesPat : tactic =>
  `(tactic| obtain ⟨$v, $st, $hr, $h⟩ := (bind_ok_iff ..).mp $h)
local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

private theorem readIf {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {x y : α}
    {next : α → SolanaM β} {s t : SvmState} {v : β}
    (ha : ∀ a' st, a s = .ok a' st → a' = x ∧ st = s) (hb : ∀ b' st, b s = .ok b' st → b' = y ∧ st = s)
    (h : (if c then a >>= next else b >>= next) s = .ok v t) : next (if c then x else y) s = .ok v t := by
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte] at h ⊢
  all_goals obtain ⟨_, _, r, t⟩ := (bind_ok_iff ..).mp h
  · exact (ha _ _ r).1 ▸ (ha _ _ r).2 ▸ t
  · exact (hb _ _ r).1 ▸ (hb _ _ r).2 ▸ t

section Amm
open OracleAmmMatcher OracleAdapter

private theorem u64_floor_toNat (a b : UInt64) :
    (if a > b then a - b else 1).toNat = if b.toNat < a.toNat then a.toNat - b.toNat else 1 := by
  grind

private theorem rH {α β : Type} {next : α → SolanaM β} {x : α} {v : β} {s t : SvmState}
    (h : next x s = .ok v t) : ∃ y st, next y st = .ok v t := ⟨x, s, h⟩
private theorem rS {α β : Type} {m : SolanaM α} {next : α → SolanaM β} {s t : SvmState} {v : β}
    (h : (m >>= next) s = .ok v t) : ∃ x st, next x st = .ok v t :=
  let ⟨x, st, _, h⟩ := (bind_ok_iff ..).mp h
  ⟨x, st, h⟩
private theorem rB {α β γ : Type} {m : SolanaM α} {f : α → SolanaM β} {next : γ → SolanaM β}
    {s t : SvmState} {v : β} (cont : ∀ x st, f x st = .ok v t → ∃ y st', next y st' = .ok v t)
    (h : (m >>= f) s = .ok v t) : ∃ y st, next y st = .ok v t :=
  let ⟨x, st, _, h⟩ := (bind_ok_iff ..).mp h
  cont x st h
private theorem rI {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM β} {next : α → SolanaM β}
    {s t : SvmState} {v : β} (yes : a s = .ok v t → ∃ x st, next x st = .ok v t)
    (no : b s = .ok v t → ∃ x st, next x st = .ok v t)
    (h : (if c then a else b) s = .ok v t) : ∃ x st, next x st = .ok v t :=
  ((do_ite_ok_iff ..).mp h).elim (fun x => yes x.2) fun x => no x.2
private theorem rT {α β γ : Type} {join : α → SolanaM β} {next : γ → SolanaM β} {t : SvmState} {v : β}
    (h : ∃ x st, join x st = .ok v t) (cont : ∀ x st, join x st = .ok v t → ∃ y st', next y st' = .ok v t) :
    ∃ y st, next y st = .ok v t :=
  let ⟨x, st, run⟩ := h
  cont x st run
private theorem rCI {c : Prop} [Decidable c] {a next : SolanaM Unit} {s t : SvmState}
    (yes : a s = .ok () t → ∃ st, next st = .ok () t) (h : (if c then a else next) s = .ok () t) :
    ∃ st, next st = .ok () t := ((do_ite_ok_iff ..).mp h).elim (fun x => yes x.2) fun x => ⟨s, x.2⟩

private theorem amm_jp_readback {c c2 c3 : Prop} [Decidable c] [Decidable c2] [Decidable c3]
    {P A B C D E F G H I2 J2 K2 : SolanaM Unit}
    (d execPrice fillQty reqSeq : UInt64) (s0 s' : SvmState) (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (h : (let tail : SolanaM Unit := do
            storeU64 d AmmOff.quotesBase execPrice
            storeU64 d (AmmOff.quotesBase + 8) fillQty
            storeU32 d AmmOff.magic MAGIC_MRET
            storeU32 d AmmOff.status 0
            storeU64 d AmmOff.seq reqSeq
          SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams >>= fun _ =>
          P >>= fun _ =>
          if c then (A >>= fun _ => B >>= fun _ => C >>= fun _ => D >>= fun _ => E >>= fun _ => F >>= fun _ => tail)
          else if c2 then (G >>= fun _ => tail)
          else if c3 then (H >>= fun _ => I2 >>= fun _ => J2 >>= fun _ => K2 >>= fun _ => tail)
          else tail) s0 = .ok () s') :
    s'.readU64 (d + AmmOff.quotesBase) = execPrice ∧ s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
    0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat := by
  obtain ⟨hPB, h⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPB
  obtain ⟨_, _, h⟩ := rB (fun _ _ => rI (rB fun _ _ => rB fun _ _ => rB fun _ _ => rB fun _ _ => rB fun _ _ => rS)
    (rI rS (rI (rB fun _ _ => rB fun _ _ => rB fun _ _ => rS) (rH (x := ()))))) h
  simp only [bind_ok_iff, storeU64_ok_iff, storeU32_ok_iff] at h
  rcases h with ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl⟩
  simp only [AmmOff.quotesBase, AmmOff.magic, AmmOff.status, AmmOff.seq]
  exact ⟨by svm_raw_read, by svm_raw_read, hPB.1, hPB.2⟩

private theorem skipVolume {c stale prior : Prop} [Decidable c] [Decidable stale] [Decidable prior]
    {decay sample : SolanaM UInt64} {cap : UInt64 → UInt64} {combine : UInt64 → UInt64 → UInt64}
    {next : UInt64 → SolanaM Unit} {s t : SvmState}
    (h : (if c then
      let stepSample := fun dec =>
        let finish := fun inst => pure (combine dec inst) >>= next
        if prior then sample >>= (fun x => pure (cap x) >>= finish) else pure 0 >>= finish
      if stale then pure 0 >>= stepSample else decay >>= stepSample
      else pure 0 >>= next) s = .ok () t) : ∃ x st, next x st = .ok () t :=
  rI (fun h => rT (rI rS rS h) fun _ _ h => rT (rI (rB fun _ _ => rS) rS h) fun _ _ => rS) rS h

variable {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
  {mode takerLong ramp : UInt8} {s t : SvmState} (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
  (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
    mode takerLong ramp s = .ok () t)
include hSpan hMark h

omit hMark in
/-- Whole-quote core: feed chain anchored at `s` plus every `AmmQuoteBounds` clause. -/
private theorem quoteCore : ∃ afterConfidence, AmmFeedAcceptedFrom s slot feed afterConfidence ∧
    AmmQuoteBounds d slot portfolio mid maxQty mark maxMove mode takerLong s t afterConfidence := by
  unfold oracleAmmQuoteBody at h
  obtain ⟨invSlot, hSlot, h⟩ := bind_pureM_ok h
  have h := readIf (fun _ _ h => do_readU8_ok h) (fun _ _ h => (pure_ok_iff ..).mp h) h
  have h := readIf (fun _ _ h => do_readU64_ok h) (fun _ _ h => (pure_ok_iff ..).mp h) h
  svm_clean h
  svm_peel_ext_all h
  obtain ⟨⟨clockSlot, clockTs⟩, beforeParse, hClock, h⟩ := (bind_ok_iff ..).mp h
  svm_clean h
  svm_peel_ext_all h
  obtain ⟨⟨feedPrice, confidence⟩, afterParse, hFeed, h⟩ := (bind_ok_iff ..).mp h
  step h with maxConfidence maxFillState hMaxConf
  svm_peel_step_ext h
  refine ⟨maxFillState, ⟨beforeParse, afterParse, clockSlot, clockTs,
    feedPrice, confidence, maxConfidence, hClock, hFeed, hMaxConf, hg⟩, ?_⟩
  (iterate 4 svm_peel_step_ext h)
  obtain ⟨confPad, deltaState, h⟩ := rI rS rS h
  step h with delta afterDelta hDelta
  step h with hi bandState hHi
  have hHiNat := (checkedAdd64_lift hHi).1
  have hDeltaNat (hr : 8 ≤ deltaState.stackSp.toNat) := (Math.mulDiv64_ok_spec _ _ _ _ _ _ hr hDelta).2.1
  refine ⟨invSlot, deltaState, afterDelta, delta, hSlot, hDelta, ?_⟩
  dsimp only
  (iterate 2 svm_peel_step_ext h)
  obtain ⟨_, h⟩ := rCI (fun h => by
    obtain ⟨_, _, _, h⟩ := (bind_ok_iff (m := loadU64 _ _) ..).mp h
    (iterate 4 skipStep h)
    exact ⟨_, h⟩) h
  (iterate 5 svm_peel_step_ext h)
  obtain ⟨_, _, h⟩ := skipVolume (cap := fun x => if x < BPS_DEN * VOL_SUB_SCALE then x else BPS_DEN * VOL_SUB_SCALE)
    (combine := fun dec inst => if dec + inst < BPS_DEN * VOL_SUB_SCALE then dec + inst
      else BPS_DEN * VOL_SUB_SCALE) h
  obtain ⟨_, _, h⟩ := rI (fun h => rT (rI rS (rI (rB fun _ _ => rS) (rB fun _ _ => rS)) h)
    fun _ _ => rI (rB fun _ _ => rI rS rS) rS) rS h
  let buying : Bool := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
  let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
  let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
  let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
  let reducing : Bool :=
    (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
  let maxFill := maxFillState.readU64 (slot + AmmSlotOff.maxFillQty)
  let raw := if maxQty < maxFill then maxQty else maxFill
  have hRaw : raw.toNat = min maxQty.toNat maxFill.toNat := u64_min_toNat _ _
  have hLo := u64_floor_toNat mark delta
  change _ ∧ _ ∧ _ ∧ (reducing = true → _) ∧ (reducing = false → _)
  by_cases hRed : reducing = true
  · have ht := hRed
    simp only [reducing, side, inv, leg, buying] at ht
    simp only [ht, ↓reduceIte, Bool.true_and] at h
    (iterate 2 skipStep h)
    obtain ⟨hqPos, h⟩ := SvmPeel.bind_require_ok h
    svm_norm_guard hqPos
    (iterate 2 skipStep h)
    obtain ⟨price, _, h⟩ := rI (rB fun _ _ h => rT (rI (rB fun _ _ => rS) (rB fun _ _ => rS) h)
      fun _ _ => rI rS (rB fun _ _ => rS))
      (fun h => rT (rI (rB fun _ _ => rS) (rB fun _ _ => rS) h) fun _ _ => rI rS (rB fun _ _ => rS)) h
    skipStep h
    have ⟨hp, hq, hpos, hmax⟩ := amm_jp_readback d price _ seq _ _ hSpan h
    refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, fun _ => ?_, fun hF => nomatch hRed.symm.trans hF⟩
    rw [hq, ← hRaw]
    refine ⟨?_, by simpa [raw, inv, maxFill, leg] using lt_iff_toNat.mp hqPos⟩
    simpa [Nat.min_comm] using u64_min_toNat inv raw
  · have hFalse : reducing = false := Bool.eq_false_iff.mpr hRed
    have hz := hFalse
    simp only [reducing, side, inv, leg, buying] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h
    (iterate 6 skipStep h)
    obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rB fun _ _ => rS) (rH (x := ())) h
    (iterate 6 skipStep h)
    obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rB fun _ _ => rS) rS h
    (iterate 2 skipStep h)
    obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rB fun _ _ => rI (rB fun _ _ => rI rS rS) rS) rS h
    (iterate 2 skipStep h)
    obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rS) rS h
    obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rS) rS h
    skipStep h
    obtain ⟨_, _, h⟩ := rI (rB fun _ _ => rB fun _ _ => rS) rS h
    (iterate 8 skipStep h)
    cases hb : buying
    all_goals have hb' := hb
    all_goals simp only [buying] at hb'
    · simp only [hb', Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hConfPad, h⟩ := SvmPeel.bind_require_ok h
      svm_norm_guard hConfPad
      step h with edge _ _
      obtain ⟨hPositive, h⟩ := SvmPeel.bind_require_ok h
      svm_norm_guard hPositive
      obtain ⟨hFloor, h⟩ := ite_jp_require_ok h
      obtain ⟨price, _, hP, h'⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp hP
      skipStep h'
      have ⟨hp, hq, hpos, hmax⟩ := amm_jp_readback d price _ seq _ _ hSpan h'
      have hPN : price.toNat = (((if mark < feedPrice then mark else feedPrice) - confPad) - edge).toNat :=
        congrArg UInt64.toNat hPrice
      refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, (fun hT => nomatch hFalse.symm.trans hT), fun _ => ?_⟩
      have hBidLe : price.toNat ≤ mark.toNat := by
        have h1 : (if mark < feedPrice then mark else feedPrice).toNat ≤ mark.toNat :=
          u64_min_toNat mark feedPrice ▸ Nat.min_le_left _ _
        have h2 := Nat.le_of_lt (lt_iff_toNat.mp hConfPad)
        have h3 := Nat.le_of_lt (lt_iff_toNat.mp hPositive)
        rw [hPN, toNat_sub_eq h3, toNat_sub_eq h2]
        omega
      rw [hp, hq, hRaw]
      refine ⟨rfl, (fun hT => nomatch hb.symm.trans hT), fun _ => hBidLe, fun hm =>
        ⟨hPN ▸ hLo ▸ le_iff_toNat.mp (of_decide_eq_true (hFloor (bne_iff_ne.mpr hm))),
          Nat.le_trans hBidLe (Nat.le_add_right ..)⟩⟩
    · simp only [hb', ↓reduceIte] at h
      step h with ref _ hRef
      skipStep h
      step h with ask _ hAsk
      obtain ⟨hCeil, h⟩ := ite_jp_require_ok h
      obtain ⟨price, _, hP, h'⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp hP
      skipStep h'
      have ⟨hp, hq, hpos, hmax⟩ := amm_jp_readback d price _ seq _ _ hSpan h'
      have hPN : price.toNat = ask.toNat := congrArg UInt64.toNat hPrice
      refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, (fun hT => nomatch hFalse.symm.trans hT), fun _ => ?_⟩
      have hr := (checkedAdd64_lift hRef).1
      have ha := (checkedAdd64_lift hAsk).1
      have hRefLe : mark.toNat ≤ (if mark > feedPrice then mark else feedPrice).toNat := by
        by_cases hc : feedPrice < mark
        all_goals simp only [hc, ↓reduceIte]
        · exact Nat.le_refl _
        · exact Nat.le_of_not_lt fun h => hc (lt_iff_toNat.mpr h)
      rw [hp, hq, hRaw]
      refine ⟨rfl, fun _ => by omega, (fun hF => nomatch hb.symm.trans hF),
        fun hm => ⟨?_, hPN ▸ hHiNat ▸ le_iff_toNat.mp (of_decide_eq_true (hCeil (bne_iff_ne.mpr hm)))⟩⟩
      rw [← hLo, hPN]
      by_cases hc : delta < mark
      · rw [ite_eq_left hc, toNat_sub_eq (Nat.le_of_lt (lt_iff_toNat.mp hc))]
        omega
      · rw [ite_eq_right hc]
        exact hPN ▸ hpos

theorem oracleAmm_nonReducing_clamp_exact : ∃ afterConfidence, AmmFeedAccepted slot feed afterConfidence ∧
    AmmQuoteBounds d slot portfolio mid maxQty mark maxMove mode takerLong s t afterConfidence := by
  -- `hMark` is a frozen premise: price positivity now comes from the quote's own `execPrice > 0` gate.
  have _ := hMark
  obtain ⟨st, hf, hB⟩ := quoteCore hSpan h
  exact ⟨st, ⟨s, hf⟩, hB⟩

omit hMark in
/-- Reducing-fill sizing of `oracleAmm_nonReducing_clamp_exact`, with the feed chain anchored at `s`. -/
theorem oracleAmm_reducing_clamp_exact_from : ∃ afterConfidence invSlot,
    AmmFeedAcceptedFrom s slot feed afterConfidence ∧ findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      let reducing := (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
      let cap := (afterConfidence.readU64 (slot + AmmSlotOff.maxFillQty)).toNat
      let qty := (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      reducing = true → qty = min (min maxQty.toNat cap) inv.toNat ∧ 0 < qty :=
  let ⟨st, hf, inv, _, _, _, hSlot, _, _, _, _, hR, _⟩ := quoteCore hSpan h
  ⟨st, inv, hf, hSlot, hR⟩

theorem oracleAmm_blackout_fail_closed : ∃ afterConfidence, AmmFeedAccepted slot feed afterConfidence :=
  let ⟨st, hf, _⟩ := oracleAmm_nonReducing_clamp_exact hSpan hMark h
  ⟨st, hf⟩

theorem oracleAmm_spread_edge_nonneg :
    ∃ invSlot, findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      let reducing := (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
      let price := (t.readU64 (d + AmmOff.quotesBase)).toNat
      reducing = false → (buying = false → price ≤ mark.toNat) ∧ (buying = true → mark.toNat ≤ price) :=
  let ⟨_, _, idx, _, _, _, hSlot, _, _, _, _, _, hNR⟩ := oracleAmm_nonReducing_clamp_exact hSpan hMark h
  ⟨idx, hSlot, fun hr => ⟨(hNR hr).2.2.1, (hNR hr).2.1⟩⟩

end Amm

end Percolator.Verify.AbstractCompanionSuite

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionSuite."
