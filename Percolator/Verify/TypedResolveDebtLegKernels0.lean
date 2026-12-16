import Percolator.Verify.TypedResolveDebtLegOps
import Percolator.Verify.AbstractOiLeRawKernels
import Percolator.Verify.TypedKernelInvPfl
import LeanSVM.Verify.Hygiene
/-! Split helper for `TypedResolveDebtLegKernels` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtLegKernels0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA TypedResolveDebtKernels TypedResolveDebtLegOps
open AbstractOiLeRawBase AbstractOiLeRawKernels
/-- `MktDebtOk` is invariant when `svmPflLegs` changes only in `sideRaw`- and `unreal`-neutral ways. -/
theorem mktDebtOk_of_same_sums {m : Market} {l1 l2 : List Leg} {u : Nat}
    (hRL : sideRaw SIDE_LONG l2 = sideRaw SIDE_LONG l1)
    (hRS : sideRaw SIDE_SHORT l2 = sideRaw SIDE_SHORT l1)
    (hUL : unrealLong m l2 = unrealLong m l1)
    (hUS : unrealShort m l2 = unrealShort m l1)
    (ok : MktDebtOk m l1 u) : MktDebtOk m l2 u :=
  ⟨by simpa only [FrontedDebtInv, hUL, hUS] using ok.1,
   ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, ok.2.2.2.2.2.1,
   hRL.symm ▸ ok.2.2.2.2.2.2.1, hRS.symm ▸ ok.2.2.2.2.2.2.2⟩

/-- `freeLegIfEmpty` leaves market, other legs, `sideRaw`, and `unreal` invariant for every market. -/
theorem freeLegIfEmpty_debt {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) :
    Market.read t m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    (Leg.read t (legPtrAt p i) = Leg.read s (legPtrAt p i) ∨
      (Leg.read t (legPtrAt p i) = zeroLeg ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
        (Leg.read s (legPtrAt p i)).rawBasis = 0)) ∧
    ∀ mk M,
      sideRaw SIDE_LONG (svmPflLegs mk t p) = sideRaw SIDE_LONG (svmPflLegs mk s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk t p) = sideRaw SIDE_SHORT (svmPflLegs mk s p) ∧
      unrealLong M (svmPflLegs mk t p) = unrealLong M (svmPflLegs mk s p) ∧
      unrealShort M (svmPflLegs mk t p) = unrealShort M (svmPflLegs mk s p) := by
  obtain ⟨_, hClr, hKeep, hOth, _, _, hMkt⟩ := freeLegIfEmpty_spec pf i hi s t h
  by_cases hC : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0
  · have hZ := hClr hC
    refine ⟨hMkt, hOth, Or.inr ⟨hZ, hC.2.1, hC.2.2.1⟩, fun mk M => ?_⟩
    have hO := svmOtherLegs_eq (mk := mk) hi hOth
    have hP1 := svmPflLegs_perm_split (mk := mk) (s := s) (p := p) hi
    have hP2 := svmPflLegs_perm_split (mk := mk) (s := t) (p := p) hi
    have hOf : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
    have hOpt2 : optSlotLeg mk (Leg.read t (legPtrAt p (UInt64.ofNat i.toNat))) = [] := by
      rw [hOf, hZ]
      rfl
    have hOpt1 : ∀ sd, sd = SIDE_LONG ∨ sd = SIDE_SHORT →
        sideRaw sd (optSlotLeg mk (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat))) ++
          svmOtherLegs mk s p i.toNat) = sideRaw sd (svmOtherLegs mk s p i.toNat) := by
      intro sd hsd
      rw [hOf]
      unfold optSlotLeg
      split
      · simp only [List.singleton_append]
        exact sideRaw_cons_zero sd _ _ (Or.inl hC.2.1) hsd
      · rfl
    have hUn1 : ∀ sd k, sd = SIDE_LONG ∨ sd = SIDE_SHORT →
        sideUnreal sd k (optSlotLeg mk (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat))) ++
          svmOtherLegs mk s p i.toNat) = sideUnreal sd k (svmOtherLegs mk s p i.toNat) := by
      intro sd k hsd
      rw [hOf]
      unfold optSlotLeg
      split
      · simp only [List.singleton_append]
        exact sideUnreal_cons_zero sd k _ _ (Or.inl hC.2.1) hsd
      · rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sideRaw_perm hP2, hOpt2, List.nil_append, hO, sideRaw_perm hP1, hOpt1 SIDE_LONG (Or.inl rfl)]
    · rw [sideRaw_perm hP2, hOpt2, List.nil_append, hO, sideRaw_perm hP1, hOpt1 SIDE_SHORT (Or.inr rfl)]
    · unfold unrealLong
      rw [sideUnreal_perm hP2, hOpt2, List.nil_append, hO, sideUnreal_perm hP1,
        hUn1 SIDE_LONG M.kLong.toNat (Or.inl rfl)]
    · unfold unrealShort
      rw [sideUnreal_perm hP2, hOpt2, List.nil_append, hO, sideUnreal_perm hP1,
        hUn1 SIDE_SHORT M.kShort.toNat (Or.inr rfl)]
  · have hEq := hKeep hC
    subst hEq
    exact ⟨rfl, fun _ _ _ => rfl, Or.inl rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- `findOrAllocLegSlot` either reuses an existing slot (unchanged) or allocates a flat zero-raw leg. -/
theorem findOrAllocLegSlot_debt {d m p mktKey : Ptr} (pf : PFrame d m p)
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid idx : UInt64} {s t : SvmState} (h : findOrAllocLegSlot p mktKey mid s = .ok idx t) :
    idx.toNat < 8 ∧ Market.read t m = Market.read s m ∧
    (Leg.read t (legPtrAt p idx)).active ≠ 0 ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    (t = s ∨ ((Leg.read s (legPtrAt p idx)).active = 0 ∧
      (Leg.read t (legPtrAt p idx)).active = 1 ∧
      (Leg.read t (legPtrAt p idx)).market = readPubkey s mktKey ∧
      (Leg.read t (legPtrAt p idx)).marketId = mid ∧
      (Leg.read t (legPtrAt p idx)).side = SIDE_FLAT ∧
      (Leg.read t (legPtrAt p idx)).rawBasis = 0)) ∧
    ∀ mk M,
      sideRaw SIDE_LONG (svmPflLegs mk t p) = sideRaw SIDE_LONG (svmPflLegs mk s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk t p) = sideRaw SIDE_SHORT (svmPflLegs mk s p) ∧
      unrealLong M (svmPflLegs mk t p) = unrealLong M (svmPflLegs mk s p) ∧
      unrealShort M (svmPflLegs mk t p) = unrealShort M (svmPflLegs mk s p) := by
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, hFirst⟩ := findLegLoop_spec p mid 0 found s scanned scan
  subst scanned
  split at rest
  · rename_i hLt
    svm_peel_body rest
    subst idx t
    have hi : found.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLt
    have hAct : (Leg.read s (legPtrAt p found)).active ≠ 0 := hFirst.active hLt
    exact ⟨hi, rfl, hAct, fun _ _ _ => rfl, Or.inl rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨empty, scanned, emptyScan, tail⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨hs, _, unused⟩ := TypedKernelInvPfl.findEmptySlotLoop_pure p _ 0 empty _ _ rfl emptyScan
    subst scanned
    svm_step_one tail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    have hOldAct : (Leg.read s (legPtrAt p empty)).active = 0 := unused hi
    have f := pf.leg hi
    have c : Ctx s s d m p (legPtrAt p empty) (Dex.read s d) (Market.read s m)
        (PortfolioHeader.read s p) (Leg.read s (legPtrAt p empty)) := Ctx.init
    have djl : spansDisjoint (legPtrAt p empty) Leg.size mktKey 32 := by
      rw [← legLayout_ptr]
      have hExt : (legLayout.totalSpan p).Disjoint (mktKey, 32) := spansDisjoint_symm hK
      exact (legLayout.elemSpan_within_totalSpan pf.vp hi).disjoint hExt
    have dj : spansDisjoint (legPtrAt p empty + Leg.marketOff) 32 mktKey 32 := by
      have hOff := f.vl.field_noWrap (off := Leg.marketOff) (w := 32) (by decide)
      have hSzL : Leg.size.toNat = 104 := rfl
      have hMOff : Leg.marketOff.toNat = 16 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      unfold spansDisjoint at djl ⊢
      omega
    have hNotInM : ∀ x, inSpan (legPtrAt p empty) Leg.size x → ¬ inSpan mktKey 32 x := by
      intro x hInL hM
      unfold inSpan at hInL hM
      unfold spansDisjoint at djl
      omega
    obtain ⟨_, s1, hSet1, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨r1, w1⟩ := Leg.read_after_set_active (legPtrAt p empty) 1 s s1 f.vl hSet1
    have c := c.wL f (by decide) (by decide) r1 w1
    obtain ⟨_, s2, hSet2, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨r2, w2⟩ := Leg.read_after_set_side (legPtrAt p empty) SIDE_FLAT s1 s2 f.vl hSet2
    rw [c.rl] at r2
    have c := c.wL f (by decide) (by decide) r2 w2
    obtain ⟨_, s3, hSet3, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨r3, w3⟩ := Leg.read_after_set_marketId (legPtrAt p empty) mid s2 s3 f.vl hSet3
    rw [c.rl] at r3
    have c := c.wL f (by decide) (by decide) r3 w3
    obtain ⟨_, s4, hCopy, tail⟩ := (bind_ok_iff ..).mp tail
    have hEq1 : s1 = s.writeU8 (legPtrAt p empty + Leg.activeOff) 1 := (storeU8_ok_iff ..).mp hSet1
    have hEq2 : s2 = s1.writeU8 (legPtrAt p empty + Leg.sideOff) SIDE_FLAT := (storeU8_ok_iff ..).mp hSet2
    have hEq3 : s3 = s2.writeU64 (legPtrAt p empty + Leg.marketIdOff) mid := (storeU64_ok_iff ..).mp hSet3
    have hK1 : readPubkey s1 mktKey = readPubkey s mktKey :=
      readPubkey_eq_of_mem_agree hKnw fun x hx => by
        rw [hEq1]
        have hNe : x ≠ legPtrAt p empty + Leg.activeOff := fun e => hNotInM x
          (f.vl.inSpan_sub (off := Leg.activeOff) (w := 1) (by decide) (by
            unfold inSpan
            rw [e]
            have : (1 : UInt64).toNat = 1 := rfl
            omega)) hx
        simp only [SvmState.writeU8, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
    have hK2 : readPubkey s2 mktKey = readPubkey s1 mktKey :=
      readPubkey_eq_of_mem_agree hKnw fun x hx => by
        rw [hEq2]
        have hNe : x ≠ legPtrAt p empty + Leg.sideOff := fun e => hNotInM x
          (f.vl.inSpan_sub (off := Leg.sideOff) (w := 1) (by decide) (by
            unfold inSpan
            rw [e]
            have : (1 : UInt64).toNat = 1 := rfl
            omega)) hx
        simp only [SvmState.writeU8, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
    have hK3 : readPubkey s3 mktKey = readPubkey s2 mktKey :=
      readPubkey_eq_of_mem_agree hKnw fun x hx => by
        rw [hEq3]
        exact mem_writeU64_outside_span s2 (legPtrAt p empty + Leg.marketIdOff) x mid
          (by
            have hNw := (f.vl.field_noWrap (off := Leg.marketIdOff) (w := 8) (by decide)).2
            have : (8 : UInt64).toNat = 8 := rfl
            omega)
          (fun hIn => hNotInM x (f.vl.inSpan_sub (off := Leg.marketIdOff) (w := 8) (by decide) hIn) hx)
    have hKeyEq : readPubkey s3 mktKey = readPubkey s mktKey := hK3.trans (hK2.trans hK1)
    obtain ⟨rCopy, wCopy⟩ := Leg.read_after_copy_market (legPtrAt p empty) mktKey s3 s4 f.vl dj hKnw hCopy
    rw [c.rl, hKeyEq] at rCopy
    have c := c.wL f (by decide) (by decide) rCopy wCopy
    obtain ⟨_, s5, h5, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨r5, w5⟩ := Leg.read_after_set_rawBasis (legPtrAt p empty) 0 s4 s5 f.vl h5
    rw [c.rl] at r5
    have c := c.wL f (by decide) (by decide) r5 w5
    obtain ⟨_, s6, h6, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨r6, w6⟩ := Leg.read_after_set_entryK (legPtrAt p empty) K_ZERO s5 s6 f.vl h6
    rw [c.rl] at r6
    have c := c.wL f (by decide) (by decide) r6 w6
    obtain ⟨_, s7, h7, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨r7, w7⟩ := Leg.read_after_set_posPnl (legPtrAt p empty) 0 s6 s7 f.vl h7
    rw [c.rl] at r7
    have c := c.wL f (by decide) (by decide) r7 w7
    obtain ⟨_, s8, h8, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨r8, w8⟩ := Leg.read_after_set_cachedMm (legPtrAt p empty) 0 s7 s8 f.vl h8
    rw [c.rl] at r8
    have c := c.wL f (by decide) (by decide) r8 w8
    obtain ⟨_, s9, h9, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨r9, w9⟩ := Leg.read_after_set_cachedIm (legPtrAt p empty) 0 s8 s9 f.vl h9
    rw [c.rl] at r9
    have c := c.wL f (by decide) (by decide) r9 w9
    obtain ⟨_, s10, h10, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨r10, w10⟩ := Leg.read_after_set_lastRefreshSlot (legPtrAt p empty) 0 s9 s10 f.vl h10
    rw [c.rl] at r10
    have c := c.wL f (by decide) (by decide) r10 w10
    obtain ⟨_, s11, h11, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨r11, w11⟩ := Leg.read_after_set_lockedMm (legPtrAt p empty) 0 s10 s11 f.vl h11
    rw [c.rl] at r11
    have c := c.wL f (by decide) (by decide) r11 w11
    obtain ⟨hIdx, hT⟩ := (pure_ok_iff ..).mp tail
    subst idx
    have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ empty → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
      intro j hj hne
      rw [hT]
      exact Ctx.other_leg pf hi hj hne.symm c
    have hMkt : Market.read t m = Market.read s m := by
      rw [hT]
      exact c.rm
    have hFields : (Leg.read t (legPtrAt p empty)).active = 1 ∧
        (Leg.read t (legPtrAt p empty)).marketId = mid ∧
        (Leg.read t (legPtrAt p empty)).side = SIDE_FLAT ∧
        (Leg.read t (legPtrAt p empty)).rawBasis = 0 := by
      rw [hT, c.rl]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hMkRead : (Leg.read t (legPtrAt p empty)).market = readPubkey s mktKey := by
      rw [hT, c.rl]
    have hOf : UInt64.ofNat empty.toNat = empty := UInt64.ofNat_toNat
    have hOpt1 : ∀ mk, optSlotLeg mk (Leg.read s (legPtrAt p (UInt64.ofNat empty.toNat))) = [] := by
      intro mk
      rw [hOf]
      simp [optSlotLeg, hOldAct]
    have hActT : (Leg.read t (legPtrAt p empty)).active ≠ 0 := by
      rw [hFields.1]
      decide
    refine ⟨hi, hMkt, hActT, hOth,
      Or.inr ⟨hOldAct, hFields.1, hMkRead, hFields.2.1, hFields.2.2.1, hFields.2.2.2⟩, fun mk M => ?_⟩
    have hO := svmOtherLegs_eq (mk := mk) hi hOth
    have hP1 := svmPflLegs_perm_split (mk := mk) (s := s) (p := p) hi
    have hP2 := svmPflLegs_perm_split (mk := mk) (s := t) (p := p) hi
    have hOpt2R : ∀ sd, sd = SIDE_LONG ∨ sd = SIDE_SHORT →
        sideRaw sd (optSlotLeg mk (Leg.read t (legPtrAt p (UInt64.ofNat empty.toNat))) ++
          svmOtherLegs mk t p empty.toNat) = sideRaw sd (svmOtherLegs mk s p empty.toNat) := by
      intro sd hsd
      rw [hOf, hO]
      unfold optSlotLeg
      split
      · simp only [List.singleton_append]
        exact sideRaw_cons_zero sd _ _ (Or.inl hFields.2.2.1) hsd
      · rfl
    have hOpt2U : ∀ sd k, sd = SIDE_LONG ∨ sd = SIDE_SHORT →
        sideUnreal sd k (optSlotLeg mk (Leg.read t (legPtrAt p (UInt64.ofNat empty.toNat))) ++
          svmOtherLegs mk t p empty.toNat) = sideUnreal sd k (svmOtherLegs mk s p empty.toNat) := by
      intro sd k hsd
      rw [hOf, hO]
      unfold optSlotLeg
      split
      · simp only [List.singleton_append]
        exact sideUnreal_cons_zero sd k _ _ (Or.inl hFields.2.2.1) hsd
      · rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sideRaw_perm hP2, hOpt2R SIDE_LONG (Or.inl rfl), sideRaw_perm hP1, hOpt1 mk, List.nil_append]
    · rw [sideRaw_perm hP2, hOpt2R SIDE_SHORT (Or.inr rfl), sideRaw_perm hP1, hOpt1 mk, List.nil_append]
    · unfold unrealLong
      rw [sideUnreal_perm hP2, hOpt2U SIDE_LONG M.kLong.toNat (Or.inl rfl),
        sideUnreal_perm hP1, hOpt1 mk, List.nil_append]
    · unfold unrealShort
      rw [sideUnreal_perm hP2, hOpt2U SIDE_SHORT M.kShort.toNat (Or.inr rfl),
        sideUnreal_perm hP1, hOpt1 mk, List.nil_append]

#print axioms findOrAllocLegSlot_debt
end Percolator.Verify.TypedResolveDebtLegKernels0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtLegKernels0."
