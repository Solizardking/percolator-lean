import Percolator.Verify.AbstractLiqMultiExistsE

namespace Percolator.Verify.AbstractLiqMultiExistsF

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownTrace AbstractWindDownAndLiveness TypedGeneralLiveness
/-- Generalized `debitFreeK` allowing arbitrary `L.lockedMm ≤ H.totalLockedMm`. Flattens leg `i`,
decrements `activeLegs`, releases `L.lockedMm` back to `H.capital`, frees leg `i` to `zeroLeg`,
and preserves all 7 sibling leg slots `j ≠ i` identically. -/
theorem multiLeg_debitFreeK_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40) (active : L.active ≠ 0)
    (pnl : L.posPnl = 0) (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (count : 1 ≤ M.activeLegs.toNat)
    (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (cap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, TypedLiqPhases.debitFreeK m p i L.rawBasis curSlot s = .ok () t ∧
      Dex.read t d = D ∧ Market.read t m = { M with activeLegs := M.activeLegs - 1 } ∧
      PortfolioHeader.read t p =
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
                 capital := H.capital + L.lockedMm, totalLockedMm := H.totalLockedMm - L.lockedMm } ∧
      Leg.read t (legPtrAt p i) = zeroLeg ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) ∧
      MemStackOr s0 t (Op17Wall d m p (legPtrAt p i)) := by
  have f := pf.leg hi
  obtain ⟨b, raw, spb, cb⟩ := ctx_set_Leg_rawBasis f c 0
  obtain ⟨e, side, spe, ce⟩ := ctx_set_Leg_side f cb SIDE_FLAT
  obtain ⟨_, v, debit, spv, cv⟩ := ctx_sub_Market_activeLegs f ce 1 count
  have roomV : StackRoom v 40 := room.of_sp_eq (spv.trans (spe.trans spb))
  obtain ⟨u, nM, nI, sync, _, _, _, flat, cu, _⟩ := sync_run pf hi curSlot cv roomV (Or.inl rfl) mm im hlock cap
  obtain ⟨rfl, rfl⟩ := flat rfl
  have hReb : lockRebal L.lockedMm 0 H.capital H.totalLockedMm =
      (0, H.capital + L.lockedMm, H.totalLockedMm - L.lockedMm) := by
    by_cases hgt : L.lockedMm > 0
    · simp only [lockRebal, hgt, UInt64.sub_zero, ↓reduceIte]
    · simp [lockRebal, u64_eq_zero_of_not_pos hgt]
  obtain ⟨t, free⟩ := op17_freeLeg_total p i u
  obtain ⟨writes, zero, _, other, hdr, dex, mkt⟩ := freeLegIfEmpty_spec pf i hi u t free
  have db : debitLegRaw m p i L.rawBasis curSlot s = .ok () u := by
    unfold debitLegRaw
    refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
    simp only [UInt64.sub_self, beq_self_eq_true, ↓reduceIte]
    exact bind_step raw (bind_step side (bind_step debit sync))
  refine ⟨t, bind_step db free, dex.trans cu.rd, mkt.trans cu.rm, hdr.trans (cu.rh ▸ by simp [hReb]),
    zero (cu.rl ▸ by simp [active, pnl, hReb]),
    fun j hj ne => (other j hj ne).trans (Ctx.other_leg pf hi hj (Ne.symm ne) cu),
    (op17_wall_of_ctx f cu).trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes)⟩
theorem proportionalOiForRawU64_run_pub (rawClose oiSide rawSide : UInt64) {s : SvmState} (room : StackRoom s 8)
    (hrc : rawClose.toNat ≤ rawSide.toNat) :
    ∃ eff t, proportionalOiForRawU64 rawClose oiSide rawSide s = .ok eff t ∧ eff.toNat ≤ oiSide.toNat ∧
      (0 < oiSide.toNat → 0 < rawSide.toNat → rawClose.toNat * oiSide.toNat ≤ eff.toNat * rawSide.toNat) ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  unfold proportionalOiForRawU64
  by_cases hz : (oiSide == 0 || rawSide == 0) = true
  · refine ⟨0, s, by simp [hz], Nat.zero_le _, fun ho hr => ?_, MemStackOr.refl _ _, StackStep.refl _ _⟩
    rcases (Bool.or_eq_true ..).mp hz with h1 | h2
    · exact absurd (congrArg UInt64.toNat (beq_iff_eq.mp h1)) (Nat.ne_of_gt ho)
    · exact absurd (congrArg UInt64.toNat (beq_iff_eq.mp h2)) (Nat.ne_of_gt hr)
  · rw [ite_eq_right hz]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
    have hoiPos : 0 < oiSide.toNat := Nat.pos_of_ne_zero fun e => hz.1 (UInt64.toNat_inj.mp e)
    have hrawPos : 0 < rawSide.toNat := Nat.pos_of_ne_zero fun e => hz.2 (UInt64.toNat_inj.mp e)
    by_cases heq : oiSide = rawSide
    · rw [ite_eq_left (beq_iff_eq.mpr heq)]
      refine ⟨minU rawClose oiSide, s, rfl,
        by simpa only [minU_toNat] using Nat.min_le_right rawClose.toNat oiSide.toNat,
        fun _ _ => by simpa only [minU_toNat, heq, Nat.min_eq_left hrc] using Nat.le_refl _,
        MemStackOr.refl _ _, StackStep.refl _ _⟩
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
      have hceilLe : (rawClose.toNat * oiSide.toNat + rawSide.toNat - 1) / rawSide.toNat ≤ oiSide.toNat := by
        have hmul := Nat.mul_le_mul_right oiSide.toNat hrc
        have hmul2 : (oiSide.toNat + 1) * rawSide.toNat = rawSide.toNat * oiSide.toNat + rawSide.toNat := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        have hlt : rawClose.toNat * oiSide.toNat + rawSide.toNat - 1 < (oiSide.toNat + 1) * rawSide.toNat := by omega
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hrawPos).mpr hlt)
      obtain ⟨q, t, run, eq, _, step, mem, _⟩ := mulDiv64Ceil_succeeds_full rawClose oiSide rawSide s hz.2
        (Nat.lt_of_le_of_lt hceilLe oiSide.toNat_lt) room
      let c1 := if q == 0 then (1 : UInt64) else q
      have hqMul : rawClose.toNat * oiSide.toNat ≤ q.toNat * rawSide.toNat := by
        unfold ceilMulDiv ceilDiv at eq
        have hmod := Nat.div_add_mod (rawClose.toNat * oiSide.toNat + rawSide.toNat - 1) rawSide.toNat
        have hrem := Nat.mod_lt (rawClose.toNat * oiSide.toNat + rawSide.toNat - 1) hrawPos
        rw [Nat.mul_comm rawSide.toNat _] at hmod
        omega
      have hc1Le : c1.toNat ≤ oiSide.toNat := if h : (q == 0) = true then
        Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat (ite_eq_left h))) hoiPos else
        Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat (ite_eq_right h))) (eq ▸ hceilLe)
      have hc1Ge : q.toNat ≤ c1.toNat := by
        dsimp only [c1]
        split
        · simp [beq_iff_eq.mp ‹_›]
        · exact Nat.le_refl _
      have heffEq : (if c1 < oiSide then c1 else oiSide) = c1 := if h : c1 < oiSide then ite_eq_left h else
        (ite_eq_right h).trans (UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.not_lt.mp h) hc1Le))
      exact ⟨if c1 < oiSide then c1 else oiSide, t, bind_step run rfl, heffEq.symm ▸ hc1Le,
        fun _ _ => heffEq.symm ▸ Nat.le_trans hqMul (Nat.mul_le_mul_right _ hc1Ge),
        memStackOr_false_of_stack mem, step⟩
/-- Pure predicate mirroring `TypedLiqPhases.adlActive`'s `belowFloor` check. -/
def adlBelowFloor (M : Market) (side : UInt8) (rawClose eff : UInt64) : Bool :=
  let minOi := if M.oiLong < M.oiShort then M.oiLong else M.oiShort
  let rL' := M.rawBasisLong - if side = SIDE_LONG then rawClose else 0
  let rS' := M.rawBasisShort - if side = SIDE_SHORT then rawClose else 0
  let remOi := minOi - eff
  let sameSideRem := if side = SIDE_LONG then rL' else rS'
  (eff == minOi && decide (sameSideRem > 0)) || (decide (eff < minOi) &&
    ((decide (rL' > 0) && decide (wdAdl remOi rL' < ADL_MIN)) ||
     (decide (rS' > 0) && decide (wdAdl remOi rS' < ADL_MIN))))
/-- Exact market record produced by `TypedLiqPhases.adlActive`. -/
def adlActiveM (M : Market) (side : UInt8) (rawClose eff : UInt64) : Market :=
  if adlBelowFloor M side rawClose eff then closeWdM { M with status := STATUS_WINDDOWN } side rawClose
  else
    let rL' := M.rawBasisLong - if side = SIDE_LONG then rawClose else 0
    let rS' := M.rawBasisShort - if side = SIDE_SHORT then rawClose else 0
    let oiL' := M.oiLong - eff
    let oiS' := M.oiShort - eff
    { M with oiLong := oiL', oiShort := oiS', rawBasisLong := rL', rawBasisShort := rS', adlLong := wdAdl oiL' rL',
             adlShort := wdAdl oiS' rS' }
theorem adlActiveM_fields (M : Market) (side : UInt8) (rawClose eff : UInt64)
    (hs : side = SIDE_LONG ∨ side = SIDE_SHORT) :
    let M' := adlActiveM M side rawClose eff
    M'.activeLegs = M.activeLegs ∧ M'.minMm = M.minMm ∧
    (if side = SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort) =
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) - rawClose := by
  unfold adlActiveM closeWdM
  split
  all_goals rcases hs with rfl | rfl
  all_goals simp [SIDE_LONG, SIDE_SHORT]
theorem sub_oi_le_sub_raw {oi raw rc eff : Nat} (hoi : oi ≤ raw)
    (hmul : 0 < oi → 0 < raw → rc * oi ≤ eff * raw) : oi - eff ≤ raw - rc := by
  by_cases h0 : oi = 0
  · simp [h0]
  · have hRPos : 0 < raw := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hoi
    have hSub1 := Nat.sub_mul oi eff raw
    have hSub2 := Nat.mul_sub_left_distrib oi raw rc
    have hMul2 := Nat.mul_le_mul_right (raw - rc) hoi
    have hComm1 := Nat.mul_comm rc oi
    have hComm2 := Nat.mul_comm (raw - rc) raw
    exact Nat.le_of_mul_le_mul_right (by omega) hRPos

end Percolator.Verify.AbstractLiqMultiExistsF

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsF."
