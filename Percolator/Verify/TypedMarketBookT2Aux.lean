import Percolator.Verify.TypedMarketBookT2Fee
import Percolator.Verify.TypedMarketBookTwoPfl
import Percolator.Verify.TypedPoolBucketT2

/-!
# In-Memory Book Preservation for Op 12 (`liquidate`) Mode 0 & Disjointness (Issue #146)

Proves `legs_disj_pflFoot`, `adlActive_book`, and `mode0Phase_book` (→ `DmpBookStep`).
-/

namespace Percolator.Verify.TypedMarketBookT2Aux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases TypedKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedLiqMode1 TypedLiqId TypedLiqEnv4
open TypedMarketSumsTransport TypedMarketSumsT1 TypedMarketSumsT2 TypedPoolBucketT2
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookKernels1 TypedMarketBookKernels2
open TypedMarketBookKernels3 TypedMarketBookT1Aux TypedMarketBookTwoPfl

theorem legs_disj_span {d m p q : Ptr} (pf : PFrame d m p)
    (hDisj : spansDisjoint p PflOff.size q PflOff.size) {s t : SvmState}
    (mem : MemStackOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan q PflOff.size x)) :
    ∀ k : UInt64, k.toNat < 8 → Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k) := fun k hk => by
  have f := pf.leg hk
  exact Leg.read_eq_of_memStackOr f.vl mem fun x hx hit =>
    hit.elim (fun h1 => not_inSpan_of_spansDisjoint f.dl hx h1) fun hit =>
      hit.elim (fun h2 => not_inSpan_of_spansDisjoint f.ml hx h2) fun h3 =>
        not_inSpan_of_spansDisjoint hDisj h3
          (Specs.legLayout.elemSpan_sub_totalSpan pf.vp hk ((legLayout_ptr p k).symm ▸ hx))

theorem legs_disj_pflFoot {d m p q : Ptr} (pf : PFrame d m p)
    (hDisj : spansDisjoint p PflOff.size q PflOff.size) {s t : SvmState}
    (mem : MemStackOr s t (PflFoot d m q)) :
    ∀ k : UInt64, k.toNat < 8 → Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k) :=
  legs_disj_span pf hDisj (mem.weaken fun _ hit =>
    hit.elim (fun h1 => Or.inl (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide) h1)) fun hit =>
      hit.elim (fun h2 => Or.inr (Or.inl (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide) h2)))
        (fun h3 => Or.inr (Or.inr h3)))

/-- `adlActive` subtracts `raw` from the victim's side `rawBasis` and preserves all other book fields. -/
theorem adlActive_book {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw : UInt64) (room : StackRoom s 48)
    (hNotRes : (Market.read s m).status ≠ STATUS_RESOLVED)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT) (h : adlActive m side raw s = .ok () t) :
    Dex.read t d = Dex.read s d ∧ (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Market.read t m).status ≠ STATUS_RESOLVED ∧
    (Market.read t m).realizedPool = (Market.read s m).realizedPool ∧
    (Market.read t m).activeLegs = (Market.read s m).activeLegs ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read t m).rawBasisLong.toNat + (if side = SIDE_LONG then raw.toNat else 0) =
      (Market.read s m).rawBasisLong.toNat ∧
    (Market.read t m).rawBasisShort.toNat + (if side = SIDE_SHORT then raw.toNat else 0) =
      (Market.read s m).rawBasisShort.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold adlActive at h
  svm_symexec h using [prop_step, adl_step]
  have c := ((c.stackOnly f hproportionalOiForRawU64_1).stackOnly f hderiveAdlU64_1).stackOnly f hderiveAdlU64_1_1
  have sr : StackRoom _ 16 := hstack.room_after (room.mono (by omega))
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · setM Market.read_after_set_status
    have next := closeSingleLegSide_book pf (side == SIDE_LONG) raw true (sr.of_sp_eq (storeU8_sp hk)) h
    have hL : (if (side == SIDE_LONG) = true then raw.toNat else 0) =
        if side = SIDE_LONG then raw.toNat else 0 := by
      simp [beq_iff_eq]
    have hS : (if (side == SIDE_LONG) = true then 0 else raw.toNat) =
        if side = SIDE_SHORT then raw.toNat else 0 := by
      rcases hSide with rfl | rfl
      all_goals simp [show SIDE_LONG ≠ SIDE_SHORT by decide, show SIDE_SHORT ≠ SIDE_LONG by decide]
    refine ⟨next.1.trans c.rd, next.2.1.trans (by rw [c.rm]), ?_,
      next.2.2.2.1.trans (by rw [c.rm]), next.2.2.2.2.1.trans (by rw [c.rm]),
      next.2.2.2.2.2.1.trans (by rw [c.rm]), ?_, ?_, fun j hj => (next.2.2.2.2.2.2.2.2 j hj).trans ?_⟩
    · rw [next.2.2.1, c.rm]
      dsimp only
      decide
    · have h1 := next.2.2.2.2.2.2.1
      rw [c.rm, hL] at h1
      exact h1
    · have h2 := next.2.2.2.2.2.2.2.1
      rw [c.rm, hS] at h2
      exact h2
    · by_cases he : j = i
      · subst j
        exact c.rl
      · exact Ctx.other_leg pf hi hj (Ne.symm he) c
  · obtain ⟨_, h⟩ := bind_require_ok h
    setM Market.read_after_set_oiLong
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_oiShort
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisLong
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisShort
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    bd
    obtain ⟨_, _, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    setM Market.read_after_set_adlLong
    have hstack := StackStep.of_sp (hstack.trans st.1) (storeU64_sp hk)
    bd
    obtain ⟨_, _, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    obtain ⟨read, writes⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
    have c := c.wM f (by decide) (by decide) (c.rm ▸ read) writes
    refine ⟨c.rd, by rw [c.rm], ?_, by rw [c.rm], by rw [c.rm], by rw [c.rm],
      ?_, ?_, fun j hj => if he : j = i then he ▸ c.rl else Ctx.other_leg pf hi hj (Ne.symm he) c⟩
    · rw [c.rm]
      exact hNotRes
    · rw [c.rm]
      dsimp only
      change (s.readU64 (m + Market.rawBasisLongOff) - if (side == SIDE_LONG) = true then raw else 0).toNat +
          (if side = SIDE_LONG then raw.toNat else 0) = (s.readU64 (m + Market.rawBasisLongOff)).toNat
      rcases hSide with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte] at *
        have hLe : raw.toNat ≤ (s.readU64 (m + Market.rawBasisLongOff)).toNat := by assumption
        rw [u64_sub_toNat hLe]
        omega
      · simp only [show (SIDE_SHORT == SIDE_LONG) = false by decide, Bool.false_eq_true,
          show SIDE_SHORT ≠ SIDE_LONG by decide, ↓reduceIte, UInt64.sub_zero, Nat.add_zero]
    · rw [c.rm]
      dsimp only
      change (s.readU64 (m + Market.rawBasisShortOff) - if (side == SIDE_SHORT) = true then raw else 0).toNat +
          (if side = SIDE_SHORT then raw.toNat else 0) = (s.readU64 (m + Market.rawBasisShortOff)).toNat
      rcases hSide with rfl | rfl
      · simp only [show (SIDE_LONG == SIDE_SHORT) = false by decide, Bool.false_eq_true,
          show SIDE_LONG ≠ SIDE_SHORT by decide, ↓reduceIte, UInt64.sub_zero, Nat.add_zero]
      · simp only [beq_self_eq_true, ↓reduceIte] at *
        have hLe : raw.toNat ≤ (s.readU64 (m + Market.rawBasisShortOff)).toNat := by assumption
        rw [u64_sub_toNat hLe]
        omega

/-- Liquidation mode 0 tail (`closeSingleLegSide`/`adlActive` + `debitLegRaw` + `freeLegIfEmpty`)
    satisfies `DmpBookStep`. -/
theorem mode0Phase_book {d m p i : Ptr} {mk : Pubkey} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw cur : UInt64) (room : StackRoom s 128)
    (hNotRes : (Market.read s m).status ≠ STATUS_RESOLVED)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hMkt : (Leg.read s (legPtrAt p i)).market = mk)
    (hMid : (Leg.read s (legPtrAt p i)).marketId = (Market.read s m).marketId)
    (hSideEq : (Leg.read s (legPtrAt p i)).side = side)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (hLe : raw.toNat ≤ (Leg.read s (legPtrAt p i)).rawBasis.toNat)
    (h : mode0Phase m p i side raw cur s = .ok () t) : DmpBookStep d m p mk i s t := by
  replace h := bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨_, u, close, h⟩ := (bind_ok_iff ..).mp h
  have cb : Dex.read u d = Dex.read s d ∧ (Market.read u m).marketId = (Market.read s m).marketId ∧
      (Market.read u m).status ≠ STATUS_RESOLVED ∧
      (Market.read u m).realizedPool = (Market.read s m).realizedPool ∧
      (Market.read u m).activeLegs = (Market.read s m).activeLegs ∧
      (Market.read u m).totalPosPnl = (Market.read s m).totalPosPnl ∧
      (Market.read u m).rawBasisLong.toNat + (if side = SIDE_LONG then raw.toNat else 0) =
        (Market.read s m).rawBasisLong.toNat ∧
      (Market.read u m).rawBasisShort.toNat + (if side = SIDE_SHORT then raw.toNat else 0) =
        (Market.read s m).rawBasisShort.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
    split at close
    · have c := closeSingleLegSide_book pf (side == SIDE_LONG) raw true (room.mono (by omega)) close
      refine ⟨c.1, c.2.1, c.2.2.1 ▸ hNotRes, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, ?_, ?_, c.2.2.2.2.2.2.2.2⟩
      · simpa only [beq_iff_eq] using c.2.2.2.2.2.2.1
      · rcases hSide with rfl | rfl
        · simpa only [beq_self_eq_true, ↓reduceIte, show SIDE_LONG ≠ SIDE_SHORT by decide] using c.2.2.2.2.2.2.2.1
        · simpa only [show (SIDE_SHORT == SIDE_LONG) = false by decide, Bool.false_eq_true, ↓reduceIte]
            using c.2.2.2.2.2.2.2.1
    · exact adlActive_book pf hi side raw (room.mono (by omega)) hNotRes hSide close
  have step : StackStep s u 64 := (IdK.run (hr := fun _ => room.mono (by omega)) (hok := close) (by
    have c := cl3 false d m
    apply IdK.mono
    unfold adlActive proportionalOiForRawU64 deriveAdlU64
    ikunf
    repeat' first | exact close_idk3_long pf _ _ | exact close_idk3_short pf _ _ | ik3s | omega)).1
  bdn ret v debit
  have huL := cb.2.2.2.2.2.2.2.2 i hi
  have db := debitLegRaw_book pf hi (step.room_after (room.mono (by omega))) (huL ▸ hLe) debit
  have fb := freeLegIfEmpty_book pf hi h
  have hFreeC := slot_contributions_free (mk := mk) fb.2.2.2.1
  have hHalf : HalfLegWf (Leg.read v (legPtrAt p i)) := fun _ => by
    by_cases hEq : (Leg.read u (legPtrAt p i)).rawBasis = raw
    · exact Or.inr ⟨db.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (ite_eq_left hEq),
        UInt64.toNat_inj.mp (db.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by
          rw [hEq, Nat.sub_self]
          rfl)),
        db.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hEq⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [db.2.2.2.2.2.2.2.2.2.2.2.2.1, ite_eq_right hEq, huL, hSideEq]
        exact hSide
      · rw [db.2.2.2.2.2.2.2.2.2.2.2.2.2.1, huL]
        have hNe : (Leg.read s (legPtrAt p i)).rawBasis.toNat ≠ raw.toNat := fun hN =>
          hEq (huL ▸ UInt64.toNat_inj.mp hN)
        omega
  refine ⟨by
      unfold ResidualDelta
      rw [fb.1, db.1, cb.1, fb.2.1, db.2.2.2.1, cb.2.2.2.1],
    congrArg Dex.nextMarketId (fb.1.trans (db.1.trans cb.1)),
    (congrArg Market.marketId fb.2.1).trans (db.2.1.trans cb.2.1),
    fun _ hSt => absurd (db.2.2.1.symm.trans ((congrArg Market.status fb.2.1).symm.trans hSt)) cb.2.2.1,
    hi, fun j hj hne => (fb.2.2.1 j hj hne).trans ((db.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj hne).trans
      (cb.2.2.2.2.2.2.2.2 j hj)), fun _ => fb.2.2.2.2 hHalf,
    Or.inr ⟨hAct, hMkt, hMid, ?_⟩, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · rcases fb.2.2.2.1 with hEq | ⟨hZ, _⟩
    · rw [hEq]
      exact Or.inr ⟨db.2.2.2.2.2.2.2.2.2.1.trans (huL ▸ hMkt),
        db.2.2.2.2.2.2.2.2.2.2.1.trans (huL ▸ hMid)⟩
    · rw [hZ]
      exact Or.inl rfl
  · rw [fb.2.1, db.2.2.2.2.1, hFreeC.1]
    simp only [slotLong, db.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.1,
      db.2.2.2.2.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.2.2.2.2.1, huL, hAct, hMkt, hSideEq,
      ne_eq, not_false_eq_true]
    have hL := cb.2.2.2.2.2.2.1
    by_cases hEq : (Leg.read s (legPtrAt p i)).rawBasis = raw
    all_goals rcases hSide with rfl | rfl
    all_goals simp only [hEq, ↓reduceIte, show SIDE_FLAT ≠ SIDE_LONG by decide,
      show SIDE_SHORT ≠ SIDE_LONG by decide, and_true, and_false] at hL ⊢
    all_goals omega
  · rw [fb.2.1, db.2.2.2.2.2.1, hFreeC.2.1]
    simp only [slotShort, db.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.1,
      db.2.2.2.2.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.2.2.2.2.1, huL, hAct, hMkt, hSideEq,
      ne_eq, not_false_eq_true]
    have hS := cb.2.2.2.2.2.2.2.1
    by_cases hEq : (Leg.read s (legPtrAt p i)).rawBasis = raw
    all_goals rcases hSide with rfl | rfl
    all_goals simp only [hEq, ↓reduceIte, show SIDE_FLAT ≠ SIDE_SHORT by decide,
      show SIDE_LONG ≠ SIDE_SHORT by decide, and_true, and_false] at hS ⊢
    all_goals omega
  · rw [fb.2.1, hFreeC.2.2.1]
    have hA := db.2.2.2.2.2.2.2.1
    rw [cb.2.2.2.2.1, huL] at hA
    simp only [slotActive, db.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.1,
      db.2.2.2.2.2.2.2.2.2.2.2.2.1, huL, hAct, hMkt, hSideEq, ne_eq, not_false_eq_true]
    by_cases hEq : (Leg.read s (legPtrAt p i)).rawBasis = raw
    all_goals rcases hSide with rfl | rfl
    all_goals simp only [hEq, ↓reduceIte, show SIDE_LONG ≠ SIDE_FLAT by decide,
      show SIDE_SHORT ≠ SIDE_FLAT by decide, and_true, and_false, not_true_eq_false, not_false_eq_true] at hA ⊢
    all_goals omega
  · rw [fb.2.1, db.2.2.2.2.2.2.1, cb.2.2.2.2.2.1, hFreeC.2.2.2]
    simp only [slotPosPnl, db.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.1,
      db.2.2.2.2.2.2.2.2.2.2.2.1, huL]

#print axioms mode0Phase_book

end Percolator.Verify.TypedMarketBookT2Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT2Aux."
