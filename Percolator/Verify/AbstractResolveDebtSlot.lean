import Percolator.Verify.AbstractResolveDebtSettle
import Percolator.Verify.AbstractResolveDebtLegOps
import Percolator.Verify.AbstractKernelInvPfl
import LeanSVM.Verify.Hygiene
/-!
# Single-slot leg updates and `MktDebtOk` (Issues #158, #171)

List algebra over one portfolio's eight leg slots: settling a slot, releasing an empty slot, and
stamping a probe. The settle step rests on `AbstractResolveDebtSettle.settleAndRefreshLeg_debt_step`,
that is, on the exact Core spec.
-/
namespace Percolator.Verify.AbstractResolveDebtSlot
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtLegOps AbstractResolveDebtSettle Classical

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

/-- Lift `settleAndRefreshLeg_debt_step` onto `svmPflLegs mk s p ++ ext`. -/
theorem settle_svmPflLegs_step {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool}
    {s t : SvmState} {mk : Pubkey} {ext : List Leg} {U : Nat}
    (pf : PFrame d m p) (hi : idx.toNat < 8) (room : StackRoom s 56)
    (hAct : (Leg.read s (legPtrAt p idx)).active ≠ 0)
    (hMk : (Leg.read s (legPtrAt p idx)).market = mk)
    (validSide : (Leg.read s (legPtrAt p idx)).side = SIDE_LONG ∨
      (Leg.read s (legPtrAt p idx)).side = SIDE_SHORT ∨ (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT)
    (h : settleAndRefreshLeg d m p idx slot ab s = .ok ret t)
    (ok : MktDebtOk (Market.read s m) (svmPflLegs mk s p ++ ext) U) :
    let M := Market.read s m
    let H := PortfolioHeader.read s p
    let L := Leg.read s (legPtrAt p idx)
    let uDelta := if ab then legUncoveredDebt M H L else 0
    uncovered ret.toNat M.buffer.toNat = uDelta ∧
    MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) (U + uDelta + refreshSatExcess M L) ∧
    MktPosFieldsEq M (Market.read t m) ∧
    ((Market.read t m).status = STATUS_ACTIVE → M.status = STATUS_ACTIVE) ∧
    LegPosFieldsEq L (Leg.read t (legPtrAt p idx)) ∧
    ((Leg.read t (legPtrAt p idx)).side ≠ SIDE_FLAT → 0 < (Leg.read t (legPtrAt p idx)).rawBasis.toNat →
      (Leg.read t (legPtrAt p idx)).entryK.toNat =
        TypedChainComposition.kSideOf (Market.read t m) (Leg.read t (legPtrAt p idx)).side) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    (∀ mk', mk' ≠ mk → svmPflLegs mk' t p = svmPflLegs mk' s p) := by
  have hOf : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
  have hOptS : optSlotLeg mk (Leg.read s (legPtrAt p (UInt64.ofNat idx.toNat))) =
      [Leg.read s (legPtrAt p idx)] := by
    rw [hOf]
    unfold optSlotLeg
    simp [hAct, hMk]
  have hPS := (svmPflLegs_perm_split (mk := mk) (s := s) (p := p) hi).append_right ext
  rw [hOptS, List.append_assoc] at hPS
  have okSplit : MktDebtOk (Market.read s m)
      ([] ++ [Leg.read s (legPtrAt p idx)] ++ (svmOtherLegs mk s p idx.toNat ++ ext)) U := by
    simpa only [List.nil_append, List.singleton_append] using mktDebtOk_perm hPS ok
  obtain ⟨hCov, hOkT, hMktPos, hStEq, hLegPos, hSettled, hOth⟩ :=
    settleAndRefreshLeg_debt_step pf hi room validSide h okSplit
  have hOptT : optSlotLeg mk (Leg.read t (legPtrAt p (UInt64.ofNat idx.toNat))) =
      [Leg.read t (legPtrAt p idx)] := by
    rw [hOf]
    unfold optSlotLeg
    rw [hLegPos.1, hLegPos.2.1]
    simp [hAct, hMk]
  have hPT := (svmPflLegs_perm_split (mk := mk) (s := t) (p := p) hi).append_right ext
  rw [hOptT, svmOtherLegs_eq hi hOth, List.append_assoc] at hPT
  have hOkPost : MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext)
      (U + (if ab then legUncoveredDebt (Market.read s m) (PortfolioHeader.read s p)
        (Leg.read s (legPtrAt p idx)) else 0) +
        refreshSatExcess (Market.read s m) (Leg.read s (legPtrAt p idx))) :=
    mktDebtOk_perm hPT.symm (by simpa only [List.nil_append, List.singleton_append] using hOkT)
  have hOtherMkt : ∀ mk', mk' ≠ mk → svmPflLegs mk' t p = svmPflLegs mk' s p := by
    intro mk' hNe
    unfold svmPflLegs
    have hMap : ∀ j ∈ List.range MAX_LEGS.toNat,
        ((Leg.read t (legPtrAt p (UInt64.ofNat j))).active != 0 &&
          (Leg.read t (legPtrAt p (UInt64.ofNat j))).market == mk') =
        ((Leg.read s (legPtrAt p (UInt64.ofNat j))).active != 0 &&
          (Leg.read s (legPtrAt p (UInt64.ofNat j))).market == mk') ∧
        ((Leg.read t (legPtrAt p (UInt64.ofNat j))).active != 0 &&
          (Leg.read t (legPtrAt p (UInt64.ofNat j))).market == mk' →
          Leg.read t (legPtrAt p (UInt64.ofNat j)) = Leg.read s (legPtrAt p (UInt64.ofNat j))) := by
      intro j hj
      have hj8 : j < 8 := List.mem_range.mp hj
      by_cases hji : j = idx.toNat
      · subst hji
        rw [hOf, hLegPos.1, hLegPos.2.1, hMk]
        have hF : (mk == mk') = false := beq_false_of_ne hNe.symm
        simp only [hF, Bool.and_false]
        exact ⟨trivial, fun h => absurd h (by decide)⟩
      · have hJNe : UInt64.ofNat j ≠ idx := by
          intro hEq
          have hN : (UInt64.ofNat j).toNat = idx.toNat := congrArg UInt64.toNat hEq
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
          exact hji hN
        have hJ8 : (UInt64.ofNat j).toNat < 8 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          exact hj8
        have hEq := hOth (UInt64.ofNat j) hJ8 hJNe
        rw [hEq]
        exact ⟨rfl, fun _ => rfl⟩
    generalize List.range MAX_LEGS.toNat = js at hMap ⊢
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.map_cons, List.filter_cons]
      have hJ := hMap j List.mem_cons_self
      rw [hJ.1]
      split
      · rename_i hCond
        rw [hJ.2 (by
          rw [← hJ.1] at hCond
          exact hCond), ih fun x hx => hMap x (List.mem_cons_of_mem _ hx)]
      · exact ih fun x hx => hMap x (List.mem_cons_of_mem _ hx)
  exact ⟨hCov, hOkPost, hMktPos, hStEq, hLegPos, hSettled, hOth, hOtherMkt⟩

/-- Stamping `bankruptMark` / `lastRefreshSlot` on a slot keeps `MktDebtOk` and leg well-formedness. -/
theorem probe_debt {w : TypedWorld} {c : AccountDb} {d m p i : Ptr} {mk : Pubkey} {ext : List Leg} {u : Nat}
    (pf : PFrame d m p) (hi : i.toNat < 8) {s sM s5 t : SvmState} (slot : UInt64)
    (mem : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) slot s5 = .ok () t)
    (hOk : MktDebtOk (Market.read s m) (svmPflLegs mk s p ++ ext) u)
    (hWf : ∀ j < 8,
      let l := Leg.read s (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0))) :
    MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) u ∧
    (∀ j < 8,
      let l := Leg.read t (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0))) ∧
    ∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) := by
  have f := pf.leg hi
  have c0 := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f mem
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c1 := c0.wL f (by decide) (by decide) (c0.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r2) w2
  have hOf : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
  have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm c2
  have hSum : ∀ mk' M',
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) := by
    intro mk' M'
    have hP1 := svmPflLegs_perm_split (mk := mk') (s := s) (p := p) hi
    have hP2 := svmPflLegs_perm_split (mk := mk') (s := t) (p := p) hi
    rw [svmOtherLegs_eq hi hOth] at hP2
    have hSameOpt : ∀ sd k,
        sideRaw sd (optSlotLeg mk' (Leg.read t (legPtrAt p (UInt64.ofNat i.toNat)))) =
          sideRaw sd (optSlotLeg mk' (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat)))) ∧
        sideUnreal sd k (optSlotLeg mk' (Leg.read t (legPtrAt p (UInt64.ofNat i.toNat)))) =
          sideUnreal sd k (optSlotLeg mk' (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat)))) := by
      intro sd k
      rw [hOf, c2.rl]
      unfold optSlotLeg
      by_cases hC : ((Leg.read s (legPtrAt p i)).active != 0 && (Leg.read s (legPtrAt p i)).market == mk') = true
      · simp only [hC, ↓reduceIte, sideRaw, PureChainInvariants.sumBy, sideUnreal,
          List.filter_cons, List.filter_nil]
        refine ⟨?_, ?_⟩
        all_goals
          split
          all_goals simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, legUnreal]
      · simp [hC]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sideRaw_perm hP2, sideRaw_perm hP1]
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSameOpt SIDE_LONG 0).1
    · rw [sideRaw_perm hP2, sideRaw_perm hP1]
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSameOpt SIDE_SHORT 0).1
    · unfold unrealLong
      rw [sideUnreal_perm hP2, sideUnreal_perm hP1, sideUnreal_append, sideUnreal_append]
      exact congrArg (· + _) (hSameOpt SIDE_LONG M'.kLong.toNat).2
    · unfold unrealShort
      rw [sideUnreal_perm hP2, sideUnreal_perm hP1, sideUnreal_append, sideUnreal_append]
      exact congrArg (· + _) (hSameOpt SIDE_SHORT M'.kShort.toNat).2
  refine ⟨?_, ?_, fun mk' M' _ => hSum mk' M'⟩
  · rw [c2.rm]
    apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hOk
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSum mk (Market.read s m)).1
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSum mk (Market.read s m)).2.1
    · simp only [unrealLong, sideUnreal_append]
      exact congrArg (· + _) (hSum mk (Market.read s m)).2.2.1
    · simp only [unrealShort, sideUnreal_append]
      exact congrArg (· + _) (hSum mk (Market.read s m)).2.2.2
  · intro j hj
    have hJ8 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    by_cases hji : UInt64.ofNat j = i
    · rw [hji, c2.rl]
      have hW := hWf j hj
      rw [hji] at hW
      exact hW
    · rw [hOth (UInt64.ofNat j) hJ8 hji]
      exact hWf j hj

/-- The `i`-th transaction meta key is the bundle's `i`-th slot key. -/
theorem metaKeyAt_bundle {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n) (i : Fin n) :
    metaKeyAt metas i.val = some (b.key i) := by
  unfold metaKeyAt TxSlotBundle.key
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt b.hLen)]
  rfl

end Percolator.Verify.AbstractResolveDebtSlot

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtSlot."
