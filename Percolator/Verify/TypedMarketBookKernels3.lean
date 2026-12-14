import Percolator.Verify.TypedMarketBookKernels3Aux

/-!
# Shared Kernel Specs Part 3: Leg Allocation, Free, Credit/Debit, CloseSide (Issue #146)

Proves exact book-field effects of `freeLegIfEmpty`, `findOrAllocLegSlot`, `creditLegRaw`,
`debitLegRaw`, and `closeSingleLegSide` on `PFrame d m p`.
-/

namespace Percolator.Verify.TypedMarketBookKernels3

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 TypedMarketSumsTransport TypedMarketSumsT1 TypedKernelInvPfl
open TypedPoolBucketBase TypedPoolBucketKernels TypedMarketBookBase TypedMarketBookTransport
open TypedMarketBookKernels1 TypedMarketBookKernels2
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical

open TypedMarketBookKernels3Aux
export TypedMarketBookKernels3Aux
  (freeLegIfEmpty_book slot_contributions_free findOrAllocLegSlot_book creditLegRaw_book)

theorem debitLegRaw_book {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {rawSub curSlot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (hLe : rawSub.toNat ≤ (Leg.read s (legPtrAt p i)).rawBasis.toNat)
    (h : debitLegRaw m p i rawSub curSlot s = .ok () t) :
    Dex.read t d = Dex.read s d ∧ (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Market.read t m).status = (Market.read s m).status ∧
    (Market.read t m).realizedPool = (Market.read s m).realizedPool ∧
    (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong ∧
    (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read t m).activeLegs.toNat + (if (Leg.read s (legPtrAt p i)).rawBasis = rawSub then 1 else 0) =
      (Market.read s m).activeLegs.toNat ∧
    (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
    (Leg.read t (legPtrAt p i)).market = (Leg.read s (legPtrAt p i)).market ∧
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId ∧
    (Leg.read t (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl ∧
    (Leg.read t (legPtrAt p i)).side =
      (if (Leg.read s (legPtrAt p i)).rawBasis = rawSub then SIDE_FLAT else (Leg.read s (legPtrAt p i)).side) ∧
    (Leg.read t (legPtrAt p i)).rawBasis.toNat = (Leg.read s (legPtrAt p i)).rawBasis.toNat - rawSub.toNat ∧
    ((Leg.read s (legPtrAt p i)).rawBasis = rawSub → (Leg.read t (legPtrAt p i)).lockedMm = 0) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold debitLegRaw at h
  ctx_peel h
  have hSubNat : ((Leg.read s (legPtrAt p i)).rawBasis - rawSub).toNat =
      (Leg.read s (legPtrAt p i)).rawBasis.toNat - rawSub.toNat := u64_sub_toNat hLe
  by_cases heq : (Leg.read s (legPtrAt p i)).rawBasis = rawSub
  · have hRem0 : (Leg.read s (legPtrAt p i)).rawBasis - rawSub = 0 := by
      rw [heq]
      simp
    have hbeq : ((Leg.read s (legPtrAt p i)).rawBasis - rawSub == 0) = true := beq_iff_eq.mpr hRem0
    simp only [hbeq, ↓reduceIte] at h
    ctx_peel h
    obtain ⟨newMm, _, hnM, _, out, _⟩ := syncLegMargins_spec pf hi curSlot _ t c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.set_rawBasis, Leg.set_side, Market.sub_activeLegs] at *
        grind only [→ storeU8_sp, → storeU64_sp, → subU64At_sp])) h
    have fin := c.trans out
    refine ⟨fin.rd, by rw [fin.rm], by rw [fin.rm], by rw [fin.rm], by rw [fin.rm], by rw [fin.rm],
      by rw [fin.rm], ?_, by rw [fin.rl], by rw [fin.rl], by rw [fin.rl], by rw [fin.rl],
      by rw [fin.rl, ite_eq_left heq], by
        rw [fin.rl]
        exact hSubNat,
      fun _ => by
        have hMm0 : newMm = 0 := by
          apply UInt64.toNat_inj.mp
          rw [hnM, UInt64.toNat_zero]
          unfold newMarginNat
          simp [effNat, marginAdlFloorNat]
        rw [fin.rl]
        dsimp only
        rw [hMm0]
        unfold lockRebal
        split
        · rfl
        · split
          · rename_i hlt
            have hltN := UInt64.lt_iff_toNat_lt.mp hlt
            simp only [UInt64.toNat_zero] at hltN
            omega
          · rename_i hge _
            apply UInt64.toNat_inj.mp
            have : ¬ (0 < (Leg.read s (legPtrAt p i)).lockedMm.toNat) := fun h =>
              hge (UInt64.lt_iff_toNat_lt.mpr h)
            simp only [UInt64.toNat_zero]
            omega,
      fun j hj hne => Ctx.other_leg pf hi hj hne.symm fin⟩
    rw [fin.rm, ite_eq_left heq]
    dsimp only
    u64_arith
  · have hRemNe : (Leg.read s (legPtrAt p i)).rawBasis - rawSub ≠ 0 := fun h0 => by
      have h1 : (Leg.read s (legPtrAt p i)).rawBasis.toNat - rawSub.toNat = 0 := by
        rw [← hSubNat, h0]
        rfl
      exact heq (UInt64.toNat_inj.mp (by omega))
    have hbeq : ((Leg.read s (legPtrAt p i)).rawBasis - rawSub == 0) = false := beq_false_of_ne hRemNe
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, _, _, out, _⟩ := syncLegMargins_spec pf hi curSlot _ t c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.set_rawBasis] at *
        grind only [→ storeU64_sp])) h
    have fin := c.trans out
    refine ⟨fin.rd, by rw [fin.rm], by rw [fin.rm], by rw [fin.rm], by rw [fin.rm], by rw [fin.rm],
      by rw [fin.rm], by
        rw [fin.rm, ite_eq_right heq]
        omega,
      by rw [fin.rl], by rw [fin.rl], by rw [fin.rl], by rw [fin.rl],
      by rw [fin.rl, ite_eq_right heq], by
        rw [fin.rl]
        exact hSubNat,
      fun h' => absurd h' heq, fun j hj hne => Ctx.other_leg pf hi hj hne.symm fin⟩

/-- `closeSingleLegSide` subtracts `rawB` from the chosen side's `rawBasis` and preserves all other book fields. -/
theorem closeSingleLegSide_book {d m p : Ptr} (pf : PFrame d m p) (isLong : Bool) (rawB : UInt64)
    (isWd : Bool) {s t : SvmState} (room : StackRoom s 16)
    (h : (if isLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB isWd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB isWd) s = .ok () t) :
    Dex.read t d = Dex.read s d ∧ (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Market.read t m).status = (Market.read s m).status ∧
    (Market.read t m).realizedPool = (Market.read s m).realizedPool ∧
    (Market.read t m).activeLegs = (Market.read s m).activeLegs ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read t m).rawBasisLong.toNat + (if isLong then rawB.toNat else 0) = (Market.read s m).rawBasisLong.toNat ∧
    (Market.read t m).rawBasisShort.toNat + (if isLong then 0 else rawB.toNat) = (Market.read s m).rawBasisShort.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have run : closeSingleLegSide m (InvMkt.sOi isLong) (InvMkt.sRaw isLong) (InvMkt.sAdl isLong) rawB isWd s =
      .ok () t := by
    cases isLong
    all_goals exact h
  have hSubLe : rawB.toNat ≤ (s.readU64 (m + InvMkt.sRaw isLong)).toNat := by
    have h0 := run
    unfold closeSingleLegSide at h0
    obtain ⟨_, _, hl1, h0⟩ := (bind_ok_iff ..).mp h0
    obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hl1
    obtain ⟨_, _, hl2, h0⟩ := (bind_ok_iff ..).mp h0
    obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hl2
    cases isWd
    · simp only [Bool.not_false, ↓reduceIte] at h0
      obtain ⟨_, h0⟩ := SvmPeel.bind_require_ok h0
      obtain ⟨_, _, hsub, _⟩ := (bind_ok_iff ..).mp h0
      exact ((checkedSub64_ok_iff ..).mp hsub).1
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0
      obtain ⟨_, _, hsub, _⟩ := (bind_ok_iff ..).mp h0
      exact ((checkedSub64_ok_iff ..).mp hsub).1
  obtain ⟨oi, adl, _, read, writes, _⟩ := InvMkt.closeSide_effect isLong pf.vm room run
  have hd := Dex.read_eq_of_structMemWrites pf.vd pf.vm Market.fieldSpans_fit pf.dm writes
  have hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := fun j hj =>
    Leg.read_eq_of_structMemWrites (pf.leg hj).vl pf.vm Market.fieldSpans_fit (spansDisjoint_symm (pf.leg hj).ml) writes
  let M0 := Market.read s m
  cases isLong
  · simp only [InvMkt.sRaw, Bool.false_eq_true, ↓reduceIte] at hSubLe
    change rawB.toNat ≤ M0.rawBasisShort.toNat at hSubLe
    have hM : Market.read t m =
        { M0 with oiShort := oi, rawBasisShort := M0.rawBasisShort - rawB, adlShort := adl } := by
      simpa only [InvMkt.closedSide, Bool.false_eq_true, ↓reduceIte] using read
    refine ⟨hd, by rw [hM], by rw [hM], by rw [hM], by rw [hM], by rw [hM], by
      rw [hM]
      exact Nat.add_zero _, ?_, hLegs⟩
    rw [hM]
    change (M0.rawBasisShort - rawB).toNat + rawB.toNat = M0.rawBasisShort.toNat
    rw [u64_sub_toNat hSubLe]
    omega
  · simp only [InvMkt.sRaw, ↓reduceIte] at hSubLe
    change rawB.toNat ≤ M0.rawBasisLong.toNat at hSubLe
    have hM : Market.read t m =
        { M0 with oiLong := oi, rawBasisLong := M0.rawBasisLong - rawB, adlLong := adl } := by
      simpa only [InvMkt.closedSide, ↓reduceIte] using read
    refine ⟨hd, by rw [hM], by rw [hM], by rw [hM], by rw [hM], by rw [hM], ?_, by
      rw [hM]
      exact Nat.add_zero _, hLegs⟩
    rw [hM]
    change (M0.rawBasisLong - rawB).toNat + rawB.toNat = M0.rawBasisLong.toNat
    rw [u64_sub_toNat hSubLe]
    omega

#print axioms freeLegIfEmpty_book
#print axioms findOrAllocLegSlot_book
#print axioms creditLegRaw_book
#print axioms debitLegRaw_book
#print axioms closeSingleLegSide_book

end Percolator.Verify.TypedMarketBookKernels3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookKernels3."
