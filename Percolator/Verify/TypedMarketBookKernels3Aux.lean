import Percolator.Verify.TypedMarketBookKernels2

/-!
# Shared Kernel Specs Part 3: Leg Allocation, Free, Credit/Debit, CloseSide (Issue #146)

Proves exact book-field effects of `freeLegIfEmpty`, `findOrAllocLegSlot`, `creditLegRaw`,
`debitLegRaw`, and `closeSingleLegSide` on `PFrame d m p`.
-/

namespace Percolator.Verify.TypedMarketBookKernels3Aux

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 TypedMarketSumsTransport TypedMarketSumsT1 TypedKernelInvPfl
open TypedPoolBucketBase TypedPoolBucketKernels TypedMarketBookBase TypedMarketBookTransport
open TypedMarketBookKernels1 TypedMarketBookKernels2
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical

/-- `freeLegIfEmpty` leaves dex/market/other legs unchanged and upgrades `HalfLegWf` to `LegWf`. -/
theorem freeLegIfEmpty_book {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) :
    Dex.read t d = Dex.read s d ∧ Market.read t m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    ((Leg.read t (legPtrAt p i) = Leg.read s (legPtrAt p i)) ∨
      (Leg.read t (legPtrAt p i) = zeroLeg ∧
        (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧ (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧
        (Leg.read s (legPtrAt p i)).posPnl = 0 ∧ (Leg.read s (legPtrAt p i)).lockedMm = 0)) ∧
    (HalfLegWf (Leg.read s (legPtrAt p i)) → LegWf (Leg.read t (legPtrAt p i))) := by
  obtain ⟨_, hz, hnz, hoth, _, hd, hm⟩ := freeLegIfEmpty_spec pf i hi s t h
  refine ⟨hd, hm, hoth, ?_, ?_⟩
  · by_cases hcond : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧
        (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧ (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧
        (Leg.read s (legPtrAt p i)).posPnl = 0 ∧ (Leg.read s (legPtrAt p i)).lockedMm = 0
    · exact Or.inr ⟨hz hcond, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2⟩
    · exact Or.inl (congrArg (fun st => Leg.read st (legPtrAt p i)) (hnz hcond))
  · intro hhalf hact'
    by_cases hcond : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧
        (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧ (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧
        (Leg.read s (legPtrAt p i)).posPnl = 0 ∧ (Leg.read s (legPtrAt p i)).lockedMm = 0
    · rw [hz hcond] at hact'
      exact absurd rfl hact'
    · rw [hnz hcond] at hact' ⊢
      rcases hhalf hact' with hOpen | ⟨hfl, hr0, hl0⟩
      · exact Or.inl hOpen
      · have hPnlPos : 0 < (Leg.read s (legPtrAt p i)).posPnl.toNat := by
          apply Nat.pos_of_ne_zero
          intro hp0
          exact hcond ⟨hact', hfl, hr0, UInt64.toNat_inj.mp hp0, hl0⟩
        exact Or.inr ⟨hfl, hr0, hl0, hPnlPos⟩

/-- `freeLegIfEmpty` leaves all 4 slot contributions unchanged for every market `mk`. -/
theorem slot_contributions_free {mk : Pubkey} {L L' : Leg}
    (h : L' = L ∨ (L' = zeroLeg ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.posPnl = 0 ∧ L.lockedMm = 0)) :
    slotLong mk L' = slotLong mk L ∧ slotShort mk L' = slotShort mk L ∧
    slotActive mk L' = slotActive mk L ∧ slotPosPnl mk L' = slotPosPnl mk L := by
  rcases h with rfl | ⟨rfl, hs, hr, hp, _⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp [slotLong, slotShort, slotActive, slotPosPnl, zeroLeg, hs, hr, hp]

/-- `findOrAllocLegSlot` returns either an existing matching slot unchanged, or a fresh flat zero slot
    when NO slot had `active ≠ 0 ∧ marketId = mid`. -/
theorem findOrAllocLegSlot_book {d m p key mid i : Ptr} {s t : SvmState} (pf : PFrame d m p)
    (hK : spansDisjoint key 32 p PflOff.size) (hKnw : key.toNat + 32 ≤ 2 ^ 64)
    (h : findOrAllocLegSlot p key mid s = .ok i t) :
    i.toNat < 8 ∧ Dex.read t d = Dex.read s d ∧ Market.read t m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    (Leg.read t (legPtrAt p i)).active ≠ 0 ∧ (Leg.read t (legPtrAt p i)).marketId = mid ∧
    (Leg.read t (legPtrAt p i)).market = readPubkey s key ∧
    ((t = s ∧ (Leg.read s (legPtrAt p i)).active ≠ 0) ∨
      ((∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 ∨
          (Leg.read s (legPtrAt p j)).marketId ≠ mid) ∧
        (Leg.read s (legPtrAt p i)).active = 0 ∧
        (Leg.read t (legPtrAt p i)).side = SIDE_FLAT ∧ (Leg.read t (legPtrAt p i)).rawBasis = 0 ∧
        (Leg.read t (legPtrAt p i)).posPnl = 0 ∧ (Leg.read t (legPtrAt p i)).lockedMm = 0)) := by
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSc, res⟩ := findLegLoop_spec p mid 0 found s scanned scan
  subst scanned
  split at rest
  · rename_i hit
    have hi : found.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hit
    obtain ⟨_, s1, hreq, hret⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨hmk, hS1⟩ := (Leg.require_market_ok_iff ..).mp hreq
    subst s1
    obtain ⟨hI, hT⟩ := (pure_ok_iff ..).mp hret
    subst hI
    subst t
    rcases res with ⟨_, _, ⟨hact, hmid⟩, _⟩ | ⟨rfl, _⟩
    · exact ⟨hi, rfl, rfl, fun _ _ _ => rfl, hact, hmid, hmk, Or.inl ⟨rfl, hact⟩⟩
    · exact absurd hi (by decide)
  · rename_i miss
    obtain ⟨empty, scanned2, emptyScan, tail⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨hSc2, _, unused⟩ := TypedKernelInvPfl.findEmptySlotLoop_pure p _ 0 empty _ _ rfl emptyScan
    subst scanned2
    svm_step_one tail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    have vl := (pf.leg hi).vl
    have hdisj := legMarket_disj pf hi hK
    have hNone : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 ∨
        (Leg.read s (legPtrAt p j)).marketId ≠ mid := fun j hj => by
      rcases res with ⟨hlt, _, _, _⟩ | ⟨_, hAll⟩
      · exact absurd (UInt64.lt_iff_toNat_lt.mpr hlt) miss
      · have hNot := hAll j (Nat.zero_le _) hj
        by_cases ha : (Leg.read s (legPtrAt p j)).active = 0
        · exact Or.inl ha
        · exact Or.inr fun hm => hNot ⟨ha, hm⟩
    svm_symexec tail 3
    obtain ⟨⟨⟩, s4, hCopy, tail⟩ := (bind_ok_iff ..).mp tail
    svm_symexec tail
    subst i
    have alloc := TypedKernelInvPfl.allocation_effect pf h
    have hNW := (vl.field_noWrap (off := Leg.marketOff) (w := 32) (by decide)).2.1
    have hCopyEq := (pubkeyCopy_ok_iff _ _ _ _ hdisj hNW hKnw).mp hCopy
    have hFr4 := PeelFrameAuto.pubkeyCopy_memStackOr hNW hCopy
    have hM3 : memEqOutside s₃.mem s.mem (inSpan (legPtrAt p empty) Leg.size) := by svm_frame_close
    have h4Eq (off : UInt64) (w : Nat) (hw : off.toNat + w ≤ Leg.size.toNat)
        (hd : off.toNat + w ≤ Leg.marketOff.toNat ∨ Leg.marketOff.toNat + 32 ≤ off.toNat) :
        ∀ x, inSpan (legPtrAt p empty + off) (UInt64.ofNat w) x → s4.mem x = s₃.mem x := fun x hx => by
      have hm := vl.field_noWrap hw
      have ho := vl.field_noWrap (off := Leg.marketOff) (w := 32) (by decide)
      have hwMod : (UInt64.ofNat w).toNat = w := by
        have hLt : Leg.size.toNat < 2 ^ 64 := by decide
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h1 : (legPtrAt p empty).toNat + off.toNat ≤ x.toNat ∧
          x.toNat < (legPtrAt p empty).toNat + off.toNat + w := by simpa [inSpan, hm.1, hwMod] using hx
      have hlo : STACK_MEM_HI.toNat ≤ x.toNat := by
        have := vl.1
        omega
      exact hFr4 x (not_or.mpr ⟨Nat.not_lt.mpr hlo, fun hit => by
        have h2 : (legPtrAt p empty).toNat + Leg.marketOff.toNat ≤ x.toNat ∧
            x.toNat < (legPtrAt p empty).toNat + Leg.marketOff.toNat + 32 := by simpa [inSpan, ho.1] using hit
        omega⟩)
    have hF1 : (Leg.read t (legPtrAt p empty)).active = 1 :=
      (show t.readU8 _ = s4.readU8 _ from by svm_pres_close).trans
        ((h4Eq Leg.activeOff 1 (by decide) (by decide) _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩).trans
          (show s₃.readU8 _ = 1 from by svm_pres_close))
    have hF2 : (Leg.read t (legPtrAt p empty)).side = SIDE_FLAT :=
      (show t.readU8 _ = s4.readU8 _ from by svm_pres_close).trans
        ((h4Eq Leg.sideOff 1 (by decide) (by decide) _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩).trans
          (show s₃.readU8 _ = SIDE_FLAT from by svm_pres_close))
    have hF3 : (Leg.read t (legPtrAt p empty)).marketId = mid :=
      (show t.readU64 _ = s4.readU64 _ from by svm_pres_close).trans
        ((readU64_eq_of_memEqRange (vl.field_noWrap (off := Leg.marketIdOff) (w := 8) (by decide)).2.1
          (h4Eq Leg.marketIdOff 8 (by decide) (by decide))).trans (by svm_pres_close))
    have hF4 : (Leg.read t (legPtrAt p empty)).rawBasis = 0 ∧ (Leg.read t (legPtrAt p empty)).posPnl = 0 ∧
        (Leg.read t (legPtrAt p empty)).lockedMm = 0 := by svm_pres_close
    have hMkt : (Leg.read t (legPtrAt p empty)).market = readPubkey s key := by
      have hCopyR : readPubkey s4 (legPtrAt p empty + Leg.marketOff) = readPubkey s₃ key := by
        rw [hCopyEq]
        exact readPubkey_writePubkey_same s₃ _ _ hNW
      have hAfter : readPubkey t (legPtrAt p empty + Leg.marketOff) =
          readPubkey s4 (legPtrAt p empty + Leg.marketOff) := by svm_pres_close
      have hBefore : readPubkey s₃ key = readPubkey s key :=
        readPubkey_eq_of_memEqRange hKnw fun x hx => hM3 x fun hIn =>
          not_inSpan_of_spansDisjoint (spansDisjoint_symm hK) hx
            (legLayout.elemSpan_sub_totalSpan pf.vp hi ((legLayout_ptr p empty).symm ▸ hIn))
      exact hAfter.trans (hCopyR.trans hBefore)
    exact ⟨hi, alloc.dex, alloc.market, alloc.others, hF1 ▸ (by decide : (1 : UInt8) ≠ 0), hF3, hMkt,
      Or.inr ⟨hNone, unused hi, hF2, hF4.1, hF4.2.1, hF4.2.2⟩⟩

/-- `creditLegRaw` updates `side`, `rawBasis` (`+ rawAdd`), and `activeLegs` (`+ 1` iff flat),
    preserving all other book fields and other legs. -/
theorem creditLegRaw_book {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {targetSide : UInt8} {rawAdd curSlot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (h : creditLegRaw m p i targetSide rawAdd curSlot s = .ok () t) :
    Dex.read t d = Dex.read s d ∧ (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Market.read t m).status = (Market.read s m).status ∧
    (Market.read t m).realizedPool = (Market.read s m).realizedPool ∧
    (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong ∧
    (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read t m).activeLegs.toNat =
      (Market.read s m).activeLegs.toNat + (if (Leg.read s (legPtrAt p i)).side = SIDE_FLAT then 1 else 0) ∧
    (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
    (Leg.read t (legPtrAt p i)).market = (Leg.read s (legPtrAt p i)).market ∧
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId ∧
    (Leg.read t (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl ∧
    (Leg.read t (legPtrAt p i)).side =
      (if (Leg.read s (legPtrAt p i)).side = SIDE_FLAT then targetSide else (Leg.read s (legPtrAt p i)).side) ∧
    (Leg.read t (legPtrAt p i)).rawBasis.toNat = (Leg.read s (legPtrAt p i)).rawBasis.toNat + rawAdd.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold creditLegRaw at h
  ctx_peel h
  by_cases hfl : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT
  · have hbeq : ((Leg.read s (legPtrAt p i)).side == SIDE_FLAT) = true := beq_iff_eq.mpr hfl
    simp only [hbeq, ↓reduceIte] at h
    ctx_peel h
    obtain ⟨_, _, _, _, out, _⟩ := syncLegMargins_spec pf hi curSlot _ t c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.add_rawBasis, Leg.set_side, Leg.set_entryK, Market.add_activeLegs] at *
        grind only [→ storeU8_sp, → storeU64_sp, → addU64AtErr_sp])) h
    have fin := c.trans out
    refine ⟨fin.rd, by rw [fin.rm], by rw [fin.rm], by rw [fin.rm], by rw [fin.rm], by rw [fin.rm],
      by rw [fin.rm], ?_, by rw [fin.rl], by rw [fin.rl], by rw [fin.rl], by rw [fin.rl],
      by rw [fin.rl, ite_eq_left hfl], ?_, fun j hj hne => Ctx.other_leg pf hi hj hne.symm fin⟩
    · rw [fin.rm, ite_eq_left hfl]
      dsimp only
      u64_arith
    · rw [fin.rl]
      dsimp only
      u64_arith
  · have hbeq : ((Leg.read s (legPtrAt p i)).side == SIDE_FLAT) = false := beq_false_of_ne hfl
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    ctx_peel h
    obtain ⟨_, _, _, _, out, _⟩ := syncLegMargins_spec pf hi curSlot _ t c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.add_rawBasis] at *
        grind only [→ addU64AtErr_sp])) h
    have fin := c.trans out
    refine ⟨fin.rd, by rw [fin.rm], by rw [fin.rm], by rw [fin.rm], by rw [fin.rm], by rw [fin.rm],
      by rw [fin.rm], by
        rw [fin.rm, ite_eq_right hfl]
        omega,
      by rw [fin.rl], by rw [fin.rl], by rw [fin.rl], by rw [fin.rl],
      by rw [fin.rl, ite_eq_right hfl], ?_, fun j hj hne => Ctx.other_leg pf hi hj hne.symm fin⟩
    rw [fin.rl]
    dsimp only
    u64_arith

end Percolator.Verify.TypedMarketBookKernels3Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookKernels3Aux."
