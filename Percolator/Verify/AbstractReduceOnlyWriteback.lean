import Percolator.Verify.AbstractReduceOnlyEwma

/-! AMM legacy inventory persistence, EWMA slot writeback, and response-buffer writebacks. -/

namespace Percolator.Verify.AbstractReduceOnlyWriteback

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs LeanSVM.Verify.ExecAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter Percolator.Verify.AbstractCompanionSuite
open Percolator.Verify.AbstractReduceOnlySeq

theorem persistAmmInvLegacy_exists (ctx sPtr : Ptr) (decay auth inv : UInt64) (side : UInt8)
    (s : SvmState) (_hv : SpanValid ctx AmmOff.size) (hs : SpanValid sPtr AmmOff.slotStride)
    (inside : ∀ x, inSpan sPtr AmmOff.slotStride x → inSpan ctx AmmOff.size x) :
    ∃ t, persistAmmInvLegacy sPtr decay auth inv side s = .ok () t ∧ MemStackOr s t (inSpan ctx AmmOff.size) ∧
      t.stackSp = s.stackSp ∧ (decay = 0 → auth > 0 →
        t.readU64 (sPtr + AmmSlotOff.lastAmmInv) = inv ∧ t.readU8 (sPtr + AmmSlotOff.lastAmmSide) = side) := by
  have hi := hs.field_noWrap (off := AmmSlotOff.lastAmmInv) (w := 8) (by decide)
  obtain ⟨t, run⟩ : ∃ t, persistAmmInvLegacy sPtr decay auth inv side s = .ok () t := by
    unfold persistAmmInvLegacy
    split
    all_goals svm_fwd
  refine ⟨t, run, ?_⟩
  unfold persistAmmInvLegacy at run
  svm_symexec +split run
  · exact ⟨(hs₁ ▸ MemStackOr.of_acc_writesWithin (WritesWithin.weaken (fun x hx => inside x
        (hs.inSpan_sub (off := AmmSlotOff.lastAmmInv) (by decide) hx)) (WritesWithin.rawStoreU64
        (sPtr + AmmSlotOff.lastAmmInv) inv hi.2.1)) rfl).trans_same (hs₂ ▸ MemStackOr.of_acc_writesWithin
        (WritesWithin.weaken (fun x hx => inside x (hs.inSpan_sub (off := AmmSlotOff.lastAmmSide) (by decide) hx))
        (WritesWithin.rawStoreU8 (sPtr + AmmSlotOff.lastAmmSide) side)) rfl), UInt64.toNat_inj.mp (by
          unfold StackStep at hstack
          omega), fun _ _ => ⟨by svm_frame_close, by svm_frame_close⟩⟩
  · exact ⟨hpost ▸ MemStackOr.refl _ _, hpost ▸ rfl, fun hz hp => False.elim (hc ⟨hz, hp⟩)⟩
theorem persist_writeback_cont_ok (sPtr : Ptr)
    (decaySlots authMag feedP curSlot prevSlot dt curVol curFlow ammInv : UInt64) (ammSide : UInt8)
    (s : SvmState) (W : Ptr → Prop) (K : Unit → SolanaM Unit) (P : SvmState → Prop)
    (hv : SpanValid sPtr AmmOff.slotStride) (hw : ∀ x, inSpan sPtr AmmOff.slotStride x → W x)
    (hK : ∀ t, MemStackOr s t W → ∃ u, K () t = .ok () u ∧ P u) :
    ∃ u, (do
      if decaySlots > 0 && authMag > 0 then
        storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
        storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
        storeU32 sPtr AmmSlotOff.volEwmaBps curVol.toUInt32
        storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
        storeU64 sPtr AmmSlotOff.lastAmmInv ammInv
        storeU8 sPtr AmmSlotOff.lastAmmSide ammSide
      else if decaySlots > 0 && prevSlot == 0 then storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
      else if decaySlots > 0 && dt >= decaySlots then
        storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
        storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
        storeU32 sPtr AmmSlotOff.volEwmaBps 0
        storeU32 sPtr AmmSlotOff.flowEwmaBiased FLOW_ZERO.toUInt32
      K ()) s = .ok () u ∧ P u := by
  have w8 (off : UInt64) (v : UInt8) (h : off.toNat + 1 ≤ AmmOff.slotStride.toNat) :=
    WritesWithin.weaken hw (storeU8_writesWithin (v := v) hv h)
  have w32 (off : UInt64) (v : UInt32) (h : off.toNat + 4 ≤ AmmOff.slotStride.toNat) :=
    WritesWithin.weaken hw (storeU32_writesWithin (v := v) hv h)
  have w64 (off v : UInt64) (h : off.toNat + 8 ≤ AmmOff.slotStride.toNat) :=
    WritesWithin.weaken hw (storeU64_writesWithin (v := v) hv h)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le]
  by_cases a : decaySlots > 0 ∧ authMag > 0
  · exact (ite_eq_left a) ▸ seq_wr (storeU64_self_ok ..) (w64 AmmSlotOff.lastFeedPrice feedP (by decide))
      (MemStackOr.refl s W) fun m1 => seq_wr (storeU64_self_ok ..) (w64 AmmSlotOff.lastQuoteSlot curSlot (by decide))
      m1 fun m2 => seq_wr (storeU32_self_ok ..) (w32 AmmSlotOff.volEwmaBps _ (by decide)) m2 fun m3 => seq_wr
      (storeU32_self_ok ..) (w32 AmmSlotOff.flowEwmaBiased _ (by decide)) m3 fun m4 => seq_wr (storeU64_self_ok ..)
      (w64 AmmSlotOff.lastAmmInv ammInv (by decide)) m4 fun m5 => seq_wr (storeU8_self_ok ..)
      (w8 AmmSlotOff.lastAmmSide ammSide (by decide)) m5 (hK _)
  · simp only [a, ↓reduceIte]
    by_cases b : decaySlots > 0 ∧ prevSlot = 0
    · exact (ite_eq_left b) ▸ seq_wr (storeU64_self_ok ..) (w64 AmmSlotOff.lastFeedPrice feedP (by decide))
        (MemStackOr.refl s W) (hK _)
    · simp only [b, ↓reduceIte]
      by_cases c : decaySlots > 0 ∧ decaySlots ≤ dt
      · exact (ite_eq_left c) ▸ seq_wr (storeU64_self_ok ..) (w64 AmmSlotOff.lastFeedPrice feedP (by decide))
          (MemStackOr.refl s W) fun m1 => seq_wr (storeU64_self_ok ..)
          (w64 AmmSlotOff.lastQuoteSlot curSlot (by decide)) m1 fun m2 => seq_wr (storeU32_self_ok ..)
          (w32 AmmSlotOff.volEwmaBps _ (by decide)) m2 fun m3 => seq_wr (storeU32_self_ok ..)
          (w32 AmmSlotOff.flowEwmaBiased _ (by decide)) m3 (hK _)
      · exact (ite_eq_right c) ▸ hK s (MemStackOr.refl s W)
theorem response_writes_rb_full (d : Ptr) (execPrice fillQty reqSeq : UInt64) (s : SvmState)
    (W : Ptr → Prop) (hv : SpanValid d AmmOff.size) (hw : ∀ x, inSpan d AmmOff.size x → W x) :
    ∃ u, (do
      storeU64 d AmmOff.quotesBase execPrice
      storeU64 d (AmmOff.quotesBase + 8) fillQty
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.seq reqSeq : SolanaM Unit) s = .ok () u ∧ MemStackOr s u W ∧
      u.readU64 (d + AmmOff.quotesBase) = execPrice ∧ u.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
      u.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ u.readU32 (d + AmmOff.status) = 0 ∧
      u.readU64 (d + AmmOff.seq) = reqSeq := by
  have ⟨u, run, m⟩ : ∃ u, (do
      storeU64 d AmmOff.quotesBase execPrice
      storeU64 d (AmmOff.quotesBase + 8) fillQty
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.seq reqSeq : SolanaM Unit) s = .ok () u ∧ MemStackOr s u W :=
    seq_wr (storeU64_self_ok ..) (WritesWithin.weaken hw (storeU64_writesWithin hv (by decide))) (MemStackOr.refl s W)
      fun m1 => seq_wr (storeU64_self_ok ..) (WritesWithin.weaken hw (storeU64_writesWithin hv (by decide))) m1
      fun m2 => seq_wr (storeU32_self_ok ..) (WritesWithin.weaken hw (storeU32_writesWithin hv (by decide))) m2
      fun m3 => seq_wr (storeU32_self_ok ..) (WritesWithin.weaken hw (storeU32_writesWithin hv (by decide))) m3
      fun m4 => ⟨_, storeU64_self_ok .., m4.trans_same (MemStackOr.of_acc_writesWithin
        (WritesWithin.weaken hw (storeU64_writesWithin hv (by decide))) (storeU64_self_ok ..))⟩
  refine ⟨u, run, m, ?_⟩
  svm_symexec run
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyWriteback."

end Percolator.Verify.AbstractReduceOnlyWriteback
