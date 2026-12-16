import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtRawDelta
import Percolator.Verify.AbstractResolveDebtDmp
import Percolator.Verify.AbstractOiLeRawKernels
/-!
# `TradeDebtStep` Rules for `tradeCore` & `tradeNettedCore` (Issue #158)
-/
namespace Percolator.Verify.AbstractResolveDebtTradeRules
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
private theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [UInt64.toNat_ofNat_of_lt' (by
    change j < 2 ^ 64
    omega)]
  exact hj
/-- Per-portfolio saturation potential for market `mk` in SVM state `s`. -/
def svmPflSat (mk : Pubkey) (M : Market) (s : SvmState) (p : Ptr) : Nat :=
  ((List.range MAX_LEGS.toNat).map fun j =>
    let l := Leg.read s (legPtrAt p (UInt64.ofNat j))
    if l.active != 0 && l.market == mk then refreshSatExcess M l else 0).sum
theorem svmPflSat_eq_pflSatExcess {mk : Pubkey} {M : Market} {s : SvmState} {p : Ptr} {mA pA : ChainAcct}
    (hM : M = mktOf mA) (hL : ∀ j < 8, Leg.read s (legPtrAt p (UInt64.ofNat j)) = legOf pA j) :
    svmPflSat mk M s p = pflSatExcess mk mA pA := by
  subst hM
  unfold svmPflSat pflSatExcess
  exact congrArg List.sum (List.map_congr_left fun j hj => by
    have hj8 : j < 8 := List.mem_range.mp hj
    simp only [hL j hj8])
theorem svmPflSat_eq_of_k {mk : Pubkey} {M1 M2 : Market} {s : SvmState} {p : Ptr}
    (hkL : M2.kLong = M1.kLong) (hkS : M2.kShort = M1.kShort) :
    svmPflSat mk M2 s p = svmPflSat mk M1 s p := by
  unfold svmPflSat
  exact congrArg List.sum (List.map_congr_left fun j _ => by
    dsimp only
    split
    · exact refreshSatExcess_of_k_eq hkL hkS
    · rfl)
theorem list_range_sum_update (n i : Nat) (f g : Nat → Nat) (hi : i < n)
    (hOth : ∀ j < n, j ≠ i → g j = f j) :
    ((List.range n).map f).sum + g i = ((List.range n).map g).sum + f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.map_singleton, List.map_singleton, List.sum_singleton, List.sum_singleton]
    by_cases hEq : i = m
    · subst hEq
      have hEqL : (List.range i).map g = (List.range i).map f :=
        List.map_congr_left fun j hj =>
          have hjI := List.mem_range.mp hj
          hOth j (by omega) (by omega)
      rw [hEqL]
      omega
    · have h1 := ih (by omega) (fun j hj hne => hOth j (by omega) hne)
      have hm := hOth m (by omega) (Ne.symm hEq)
      omega
theorem svmPflSat_slot_update {mk : Pubkey} {M0 M1 : Market} {s0 s1 : SvmState} {p : Ptr} {i : UInt64}
    (hi : i.toNat < 8) (hkL : M1.kLong = M0.kLong) (hkS : M1.kShort = M0.kShort)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s1 (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) :
    svmPflSat mk M0 s0 p +
      (if (Leg.read s1 (legPtrAt p i)).active != 0 && (Leg.read s1 (legPtrAt p i)).market == mk then
        refreshSatExcess M0 (Leg.read s1 (legPtrAt p i)) else 0) =
    svmPflSat mk M1 s1 p +
      (if (Leg.read s0 (legPtrAt p i)).active != 0 && (Leg.read s0 (legPtrAt p i)).market == mk then
        refreshSatExcess M0 (Leg.read s0 (legPtrAt p i)) else 0) := by
  rw [svmPflSat_eq_of_k hkL hkS]
  unfold svmPflSat
  have h := list_range_sum_update MAX_LEGS.toNat i.toNat
    (fun j => let l := Leg.read s0 (legPtrAt p (UInt64.ofNat j))
      if l.active != 0 && l.market == mk then refreshSatExcess M0 l else 0)
    (fun j => let l := Leg.read s1 (legPtrAt p (UInt64.ofNat j))
      if l.active != 0 && l.market == mk then refreshSatExcess M0 l else 0)
    hi fun j hj hne => by
      have hj8 : j < 8 := hj
      have hU : UInt64.ofNat j ≠ i := fun e => hne (by
        have h1 := congrArg UInt64.toNat e
        have h2 : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
          change j < 2 ^ 64
          omega)
        omega)
      have hL := hOth (UInt64.ofNat j) (ofNat_lt8 hj8) hU
      simp only [hL]
  simpa only [UInt64.ofNat_toNat] using h
theorem mktDebtOk_mono {M : Market} {legs : List Leg} {u1 u2 : Nat}
    (hLe : u1 ≤ u2) (h : MktDebtOk M legs u1) : MktDebtOk M legs u2 :=
  ⟨by
    have hF := h.1
    unfold FrontedDebtInv at hF ⊢
    have hM := Int.mul_le_mul_of_nonneg_right
      (show (M.realizedPool.toNat : Int) + (u1 : Int) ≤ (M.realizedPool.toNat : Int) + (u2 : Int) by omega)
      (Int.natCast_nonneg D)
    omega, h.2⟩
/-- Other-market preservation (sums + saturation potential) for one portfolio. -/
def OtherMktEq (mk : Pubkey) (s t : SvmState) (p : Ptr) : Prop :=
  ∀ mk' M', mk' ≠ mk →
    sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
    sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
    unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
    unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) ∧
    svmPflSat mk' M' t p = svmPflSat mk' M' s p
theorem OtherMktEq.refl (mk : Pubkey) (s : SvmState) (p : Ptr) : OtherMktEq mk s s p :=
  fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem OtherMktEq.trans {mk : Pubkey} {s t u : SvmState} {p : Ptr}
    (a : OtherMktEq mk s t p) (b : OtherMktEq mk t u p) : OtherMktEq mk s u p := fun mk' M' hNe =>
  let h1 := a mk' M' hNe
  let h2 := b mk' M' hNe
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩
theorem otherMktEq_of_legs {mk : Pubkey} {s t : SvmState} {p : Ptr}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    OtherMktEq mk s t p := by
  intro mk' M' _
  have hS : svmPflLegs mk' t p = svmPflLegs mk' s p := by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      exact h (UInt64.ofNat j) (ofNat_lt8 hj8))
  have hSat : svmPflSat mk' M' t p = svmPflSat mk' M' s p := by
    unfold svmPflSat
    exact congrArg List.sum (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      have hL := h (UInt64.ofNat j) (ofNat_lt8 hj8)
      simp only [hL])
  rw [hS, hSat]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem filter_map_slot_eq {α : Type} (p : α → Bool) (f g : Nat → α) (l : List Nat) (i : Nat)
    (hOth : ∀ j ∈ l, j ≠ i → g j = f j) (hf : p (f i) = false) (hg : p (g i) = false) :
    (l.map g).filter p = (l.map f).filter p := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.filter_cons]
    have htl := ih fun j hj hne => hOth j (List.mem_cons_of_mem a hj) hne
    by_cases ha : a = i
    · subst ha
      rw [hf, hg]
      exact htl
    · rw [hOth a List.mem_cons_self ha, htl]
theorem otherMktEq_of_slot_mk {mk : Pubkey} {s t : SvmState} {p : Ptr} {i : UInt64}
    (hi : i.toNat < 8)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (hPre : (Leg.read s (legPtrAt p i)).active = 0 ∨ (Leg.read s (legPtrAt p i)).market = mk)
    (hPost : (Leg.read t (legPtrAt p i)).active = 0 ∨ (Leg.read t (legPtrAt p i)).market = mk) :
    OtherMktEq mk s t p := by
  intro mk' M' hNe
  have hP : ∀ l : Leg, (l.active = 0 ∨ l.market = mk) → (l.active != 0 && l.market == mk') = false := fun l hl => by
    rcases hl with ha | hm
    · simp [ha]
    · simp [hm, beq_false_of_ne hNe.symm]
  have hS : svmPflLegs mk' t p = svmPflLegs mk' s p := by
    unfold svmPflLegs
    exact filter_map_slot_eq _ _ _ (List.range MAX_LEGS.toNat) i.toNat
      (fun j hj hne => by
        have hj8 : j < 8 := List.mem_range.mp hj
        have hU : UInt64.ofNat j ≠ i := fun e => hne (by
          have h1 := congrArg UInt64.toNat e
          have h2 : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
            change j < 2 ^ 64
            omega)
          omega)
        exact hOth (UInt64.ofNat j) (ofNat_lt8 hj8) hU)
      (by simpa only [UInt64.ofNat_toNat] using hP _ hPre)
      (by simpa only [UInt64.ofNat_toNat] using hP _ hPost)
  have hSat : svmPflSat mk' M' t p = svmPflSat mk' M' s p := by
    have hU := svmPflSat_slot_update (mk := mk') (M0 := M') (M1 := M') hi rfl rfl hOth
    have hz : ∀ l : Leg, (l.active = 0 ∨ l.market = mk) →
        (if l.active != 0 && l.market == mk' then refreshSatExcess M' l else 0) = 0 := fun l hl => by
      rw [hP l hl]
      rfl
    rw [hz _ hPre, hz _ hPost] at hU
    omega
  rw [hS, hSat]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Combined two-portfolio debt state invariant on `(m, pL, pS)` for market `mk`. -/
def TradeDebtState (pid : Pubkey) (c : AccountDb) (mk : Pubkey) (m pL pS : Ptr) (ext : List Leg)
    (u : Nat) (s : SvmState) : Prop :=
  MktDebtOk (Market.read s m) (svmPflLegs mk s pL ++ svmPflLegs mk s pS ++ ext) u ∧
  (∀ j : UInt64, j.toNat < 8 → LegWellFormed pid c (Leg.read s (legPtrAt pL j))) ∧
  (∀ j : UInt64, j.toNat < 8 → LegWellFormed pid c (Leg.read s (legPtrAt pS j)))
/-- Composable, symmetric debt-and-potential transition for `tradeCore` & `tradeNettedCore`. -/
structure TradeDebtStep (pid : Pubkey) (c : AccountDb) (mk : Pubkey) (m pL pS : Ptr) (s t : SvmState) : Prop where
  spLe : t.stackSp.toNat ≤ s.stackSp.toNat
  step : ∀ ext u, TradeDebtState pid c mk m pL pS ext u s →
    (Market.read t m).kLong = (Market.read s m).kLong ∧
    (Market.read t m).kShort = (Market.read s m).kShort ∧
    svmPflSat mk (Market.read t m) t pL + svmPflSat mk (Market.read t m) t pS ≤
      svmPflSat mk (Market.read s m) s pL + svmPflSat mk (Market.read s m) s pS ∧
    TradeDebtState pid c mk m pL pS ext
      (u + ((svmPflSat mk (Market.read s m) s pL + svmPflSat mk (Market.read s m) s pS) -
            (svmPflSat mk (Market.read t m) t pL + svmPflSat mk (Market.read t m) t pS))) t ∧
    OtherMktEq mk s t pL ∧
    OtherMktEq mk s t pS
theorem TradeDebtStep.refl (pid : Pubkey) (c : AccountDb) (mk : Pubkey) (m pL pS : Ptr) (s : SvmState) :
    TradeDebtStep pid c mk m pL pS s s :=
  ⟨Nat.le_refl _, fun _ _ h => ⟨rfl, rfl, Nat.le_refl _,
    by simpa only [Nat.sub_self, Nat.add_zero] using h,
    OtherMktEq.refl _ _ _, OtherMktEq.refl _ _ _⟩⟩
theorem TradeDebtStep.trans {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {m pL pS : Ptr} {s t u : SvmState}
    (a : TradeDebtStep pid c mk m pL pS s t) (b : TradeDebtStep pid c mk m pL pS t u) :
    TradeDebtStep pid c mk m pL pS s u :=
  ⟨Nat.le_trans b.spLe a.spLe, fun ext u0 h => by
    obtain ⟨hkL1, hkS1, hSat1, hSt1, hOL1, hOS1⟩ := a.step ext u0 h
    obtain ⟨hkL2, hkS2, hSat2, hSt2, hOL2, hOS2⟩ := b.step ext _ hSt1
    have hEq : u0 + ((svmPflSat mk (Market.read s m) s pL + svmPflSat mk (Market.read s m) s pS) -
        (svmPflSat mk (Market.read t m) t pL + svmPflSat mk (Market.read t m) t pS)) +
      ((svmPflSat mk (Market.read t m) t pL + svmPflSat mk (Market.read t m) t pS) -
        (svmPflSat mk (Market.read u m) u pL + svmPflSat mk (Market.read u m) u pS)) =
      u0 + ((svmPflSat mk (Market.read s m) s pL + svmPflSat mk (Market.read s m) s pS) -
        (svmPflSat mk (Market.read u m) u pL + svmPflSat mk (Market.read u m) u pS)) := by omega
    rw [hEq] at hSt2
    exact ⟨hkL2.trans hkL1, hkS2.trans hkS1, Nat.le_trans hSat2 hSat1, hSt2,
      hOL1.trans hOL2, hOS1.trans hOS2⟩⟩
theorem TradeDebtStep.swap {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {m pL pS : Ptr} {s t : SvmState}
    (a : TradeDebtStep pid c mk m pL pS s t) : TradeDebtStep pid c mk m pS pL s t :=
  ⟨a.spLe, fun ext u h => by
    have hPerm : List.Perm (svmPflLegs mk s pL ++ svmPflLegs mk s pS ++ ext)
        (svmPflLegs mk s pS ++ svmPflLegs mk s pL ++ ext) :=
      (List.perm_append_comm (l₁ := svmPflLegs mk s pL) (l₂ := svmPflLegs mk s pS)).append_right ext
    obtain ⟨hkL, hkS, hSat, hSt1, hOL, hOS⟩ := a.step ext u ⟨mktDebtOk_perm hPerm.symm h.1, h.2.2, h.2.1⟩
    have hPerm2 : List.Perm (svmPflLegs mk t pL ++ svmPflLegs mk t pS ++ ext)
        (svmPflLegs mk t pS ++ svmPflLegs mk t pL ++ ext) :=
      (List.perm_append_comm (l₁ := svmPflLegs mk t pL) (l₂ := svmPflLegs mk t pS)).append_right ext
    have hEq : svmPflSat mk (Market.read s m) s pL + svmPflSat mk (Market.read s m) s pS -
        (svmPflSat mk (Market.read t m) t pL + svmPflSat mk (Market.read t m) t pS) =
      svmPflSat mk (Market.read s m) s pS + svmPflSat mk (Market.read s m) s pL -
        (svmPflSat mk (Market.read t m) t pS + svmPflSat mk (Market.read t m) t pL) := by omega
    rw [hEq] at hSt1
    exact ⟨hkL, hkS, by omega, ⟨mktDebtOk_perm hPerm2 hSt1.1, hSt1.2.2, hSt1.2.1⟩, hOS, hOL⟩⟩
/-- All market fields relevant to `MktDebtOk` agree between `M1` and `M2`. -/
def MktDebtFieldsEq (M1 M2 : Market) : Prop :=
  MktPosFieldsEq M1 M2 ∧
  M2.realizedPool = M1.realizedPool ∧ M2.insFronted = M1.insFronted ∧
  M2.totalPosPnl = M1.totalPosPnl ∧ M2.status = M1.status ∧
  M2.resolvedNum = M1.resolvedNum ∧ M2.resolvedDen = M1.resolvedDen
theorem mktDebtFieldsEq_refl (M : Market) : MktDebtFieldsEq M M :=
  ⟨MktPosFieldsEq.refl M, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem TradeDebtStep.of_pres {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {m pL pS : Ptr} {s t : SvmState}
    (hM : MktDebtFieldsEq (Market.read s m) (Market.read t m))
    (hL : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j))
    (hS : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j))
    (hSp : t.stackSp.toNat ≤ s.stackSp.toNat) : TradeDebtStep pid c mk m pL pS s t := by
  obtain ⟨⟨_, _, _, hkL, hkS, hoL, hoS, hrL, hrS⟩, hRp, hIf, hPp, hSt, hRn, hRd⟩ := hM
  have hLegsL : svmPflLegs mk t pL = svmPflLegs mk s pL := by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      exact hL (UInt64.ofNat j) (ofNat_lt8 hj8))
  have hLegsS : svmPflLegs mk t pS = svmPflLegs mk s pS := by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      exact hS (UInt64.ofNat j) (ofNat_lt8 hj8))
  have hSatL : svmPflSat mk (Market.read t m) t pL = svmPflSat mk (Market.read s m) s pL := by
    rw [svmPflSat_eq_of_k hkL hkS]
    unfold svmPflSat
    exact congrArg List.sum (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      simp only [hL (UInt64.ofNat j) (ofNat_lt8 hj8)])
  have hSatS : svmPflSat mk (Market.read t m) t pS = svmPflSat mk (Market.read s m) s pS := by
    rw [svmPflSat_eq_of_k hkL hkS]
    unfold svmPflSat
    exact congrArg List.sum (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      simp only [hS (UInt64.ofNat j) (ofNat_lt8 hj8)])
  refine ⟨hSp, fun ext u h => ⟨hkL, hkS, by omega, ?_, otherMktEq_of_legs hL, otherMktEq_of_legs hS⟩⟩
  rw [hSatL, hSatS, Nat.sub_self, Nat.add_zero]
  refine ⟨?_, fun j hj => hL j hj ▸ h.2.1 j hj, fun j hj => hS j hj ▸ h.2.2 j hj⟩
  have hOk := h.1
  rw [← hLegsL, ← hLegsS] at hOk
  obtain ⟨hF, hPm, hRes, hAct, hOL, hOS, hRL, hRS⟩ := hOk
  refine ⟨?_, ?_, ?_, ?_, hoL ▸ hrL ▸ hOL, hoS ▸ hrS ▸ hOS, hrL ▸ hRL, hrS ▸ hRS⟩
  · unfold FrontedDebtInv unrealLong unrealShort at hF ⊢
    rw [hIf, hPp, hRp, hkL, hkS]
    exact hF
  · unfold PotMutex at hPm ⊢
    rw [hRp, hIf]
    exact hPm
  · intro hr
    have r0 := hRes (hSt ▸ hr)
    exact ⟨hRn ▸ hRd ▸ r0.1, hIf ▸ r0.2.1, hrL ▸ r0.2.2.1, hrS ▸ r0.2.2.2⟩
  · intro ha
    rw [hoL, hoS]
    exact hAct (hSt ▸ ha)
end Percolator.Verify.AbstractResolveDebtTradeRules
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeRules."
