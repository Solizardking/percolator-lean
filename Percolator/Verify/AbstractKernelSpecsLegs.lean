/-
  Percolator.Verify.AbstractKernelSpecsLegs
  Effective-quantity kernels, leg search loops, leg release and the freshness loop.
-/
import Percolator.Verify.AbstractKernelSpecsMath
namespace Percolator.Core.Kernels.Specs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels
theorem read_mkt_oi {m : Ptr} {s : SvmState} {M : Market} (hM : Market.read s m = M) (sd : UInt8) :
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) =
      (if sd = SIDE_LONG then M.oiLong else M.oiShort) ∧
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) =
      (if sd = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) := by
  subst hM
  by_cases hl : sd = SIDE_LONG
  all_goals simp only [hl, beq_iff_eq, ↓reduceIte, Market.read, and_self]
private theorem qty_step {rawB oi raw r : UInt64} {s s' : SvmState} {f : Nat} {m : SolanaM UInt64}
    (hm : m s = .ok r s' → r.toNat = f ∧ StepOK s s' 8)
    (h : (if (raw == 0) = true then pure 0 else if oi ≥ raw then pure rawB else m) s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else f) ∧ StepOK s s' 8 := by
  by_cases hz : raw = 0
  all_goals
    by_cases ge : oi ≥ raw
    all_goals simp only [beq_iff_eq, hz, ge, ↓reduceIte] at h ⊢
  all_goals first
    | exact hm h
    | obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨rfl, StepOK.refl _ _⟩
theorem effQtyCeil_spec {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : effQtyCeil rawB oi raw s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
      else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧ StepOK s s' 8 :=
  qty_step (fun hk => (mulDiv64Ceil_step hSp hk).2) h
theorem legCloseCap_spec {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat) ∧
    StepOK s s' 8 := qty_step (fun hk => (mulDiv64_step hSp hk).2) h
theorem activeEffQty_spec {isActive : Bool} {rawB oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : activeEffQty isActive rawB oi raw s = .ok r s') :
    r.toNat = (if isActive = true then (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
      else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) else 0) ∧ StepOK s s' 8 := by
  cases isActive
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, StepOK.refl _ _⟩
  · exact effQtyCeil_spec hSp h
theorem legEffectiveQty_spec {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {r : UInt64} (c : Ctx s0 s d m p lp D M H L) (hSp : StackRoom s 8)
    (h : legEffectiveQty m lp s = .ok r s') :
    r.toNat = (if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0 else
      let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
      let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      if raw = 0 then 0 else if oi ≥ raw then L.rawBasis.toNat
        else (L.rawBasis.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧
    StepOK s s' 8 ∧ Ctx s0 s' d m p lp D M H L := by
  unfold legEffectiveQty at h
  ctx_peel h
  by_cases hc : L.side = SIDE_FLAT ∨ L.rawBasis = 0
  all_goals simp only [Bool.or_eq_true, beq_iff_eq, hc, ↓reduceIte] at h ⊢
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, StepOK.refl _ _, c⟩
  · unfold sideEffQty at h
    ctx_peel h
    obtain ⟨hq, hs⟩ := effQtyCeil_spec hSp h
    obtain ⟨e1, e2⟩ := read_mkt_oi c.rm L.side
    exact ⟨e1 ▸ e2 ▸ hq, hs, c.stackOnly f hs.2.1⟩
/-! ### 8. Leg-array loops, `freeLegIfEmpty`, `verifyLegFreshAgainstMkt` -/
theorem lt8_of_not_ge {idx : UInt64} (h : ¬ idx ≥ MAX_LEGS) : idx.toNat < 8 :=
  UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
theorem ge8_of_ge {idx : UInt64} (h : idx ≥ MAX_LEGS) : 8 ≤ idx.toNat := UInt64.le_iff_toNat_le.mp h
theorem succ_toNat {idx : UInt64} (h : idx.toNat < 8) : (idx + 1).toNat = idx.toNat + 1 := by u64_arith
private theorem kb_dec {idx : UInt64} (h : ¬ idx ≥ MAX_LEGS) : 8 - (idx + 1).toNat < 8 - idx.toNat := by
  grind [lt8_of_not_ge, succ_toNat]
local macro_rules | `(tactic| decreasing_trivial) => `(tactic| exact kb_dec ‹_›)
def FirstRes (P : UInt64 → Prop) (idx r : UInt64) : Prop :=
  (r.toNat < 8 ∧ idx.toNat ≤ r.toNat ∧ P r ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < r.toNat → ¬ P j) ∨
  (r = MAX_LEGS ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → ¬ P j)
theorem FirstRes.stop {P : UInt64 → Prop} {idx : UInt64} (h : 8 ≤ idx.toNat) : FirstRes P idx MAX_LEGS :=
  Or.inr ⟨rfl, fun _ hj hj8 => by omega⟩
theorem FirstRes.here {P : UInt64 → Prop} {idx : UInt64} (h8 : idx.toNat < 8) (hp : P idx) : FirstRes P idx idx :=
  Or.inl ⟨h8, Nat.le_refl _, hp, fun _ hj hjr => by omega⟩
theorem legRange_step {Q : UInt64 → Prop} {idx : UInt64} {b : Nat} (h8 : idx.toNat < 8) (hq : Q idx)
    (hall : ∀ j : UInt64, (idx + 1).toNat ≤ j.toNat → j.toNat < b → Q j) (j : UInt64) (hj : idx.toNat ≤ j.toNat)
    (hjb : j.toNat < b) : Q j := by
  grind [succ_toNat]
theorem FirstRes.skip {P : UInt64 → Prop} {idx r : UInt64} (h8 : idx.toNat < 8) (hn : ¬ P idx)
    (hr : FirstRes P (idx + 1) r) : FirstRes P idx r := by
  grind [FirstRes, succ_toNat]
def LegMatch (s : SvmState) (p mid j : UInt64) : Prop :=
  (Leg.read s (legPtrAt p j)).active ≠ 0 ∧ (Leg.read s (legPtrAt p j)).marketId = mid
theorem FirstRes.active {p mid r : UInt64} {s : SvmState} (hRes : FirstRes (LegMatch s p mid) 0 r)
    (hLt : r < MAX_LEGS) : (Leg.read s (legPtrAt p r)).active ≠ 0 := by
  grind [FirstRes, LegMatch]
theorem findLegLoop_spec (p mid idx r : UInt64) (s s' : SvmState) (h : findLegLoop p mid idx s = .ok r s') :
    s' = s ∧ FirstRes (LegMatch s p mid) idx r := by
  rw [findLegLoop] at h
  svm_symexec +split h
  all_goals first
    | exact ⟨hpost, hret.symm ▸ .stop (ge8_of_ge hc)⟩
    | exact ⟨hpost, hret.symm ▸ .here (lt8_of_not_ge hc) ⟨hc_1, hc_2⟩⟩
    | exact (findLegLoop_spec p mid (idx + 1) r s s' h).imp_right
        (FirstRes.skip (lt8_of_not_ge hc) fun hm => by first | exact hc_2 hm.2 | exact hc_1 hm.1)
termination_by 8 - idx.toNat
theorem findEmptySlotLoop_spec (p idx r : UInt64) (s s' : SvmState) (h : findEmptySlotLoop p idx s = .ok r s') :
    s' = s ∧ FirstRes (fun j => (Leg.read s (legPtrAt p j)).active = 0) idx r := by
  rw [findEmptySlotLoop] at h
  svm_symexec +split h
  all_goals first
    | exact ⟨hpost, hret.symm ▸ .stop (ge8_of_ge hc)⟩
    | exact ⟨hpost, hret.symm ▸ .here (lt8_of_not_ge hc) hc_1⟩
    | exact (findEmptySlotLoop_spec p (idx + 1) r s s' h).imp_right (FirstRes.skip (lt8_of_not_ge hc) hc_1)
termination_by 8 - idx.toNat
theorem checkAllLegsFlatLoop_spec (p idx : UInt64) (s s' : SvmState) (h : checkAllLegsFlatLoop p idx s = .ok () s') :
    s' = s ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT := by
  rw [checkAllLegsFlatLoop] at h
  svm_symexec +split h
  · exact ⟨hpost, fun _ hj hj8 => absurd (ge8_of_ge hc) (by omega)⟩
  · exact (checkAllLegsFlatLoop_spec p (idx + 1) s s' h).imp_right (legRange_step (lt8_of_not_ge hc) hreq)
termination_by 8 - idx.toNat
theorem checkAllLegsFlatLoop_succeeds (p idx : UInt64) (s : SvmState)
    (hflat : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) :
    checkAllLegsFlatLoop p idx s = .ok () s := by
  rw [checkAllLegsFlatLoop]
  split
  · rfl
  · have h8 := lt8_of_not_ge ‹_›
    have hab := hflat idx (Nat.le_refl _) h8
    exact (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨(), s,
      (require_ok_iff ..).mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hab.1, beq_iff_eq.mpr hab.2⟩, rfl⟩,
      checkAllLegsFlatLoop_succeeds p (idx + 1) s fun j hj hj8 => hflat j (by grind [succ_toNat]) hj8⟩⟩⟩
termination_by 8 - idx.toNat
theorem zeroWordsLoop_eq (base : UInt64) : ∀ (n : Nat) (o w : UInt64), w.toNat = n →
    zeroWordsLoop base o w = CPI.zeroWords base o w := by
  rintro _ o w -
  fun_induction zeroWordsLoop base o w
  all_goals grind [CPI.zeroWords]
def zeroLeg : Leg :=
  { active := 0, side := 0, bankruptMark := 0, postOracle := 0, marketId := 0, market := Pubkey.zero,
    rawBasis := 0, entryK := 0, posPnl := 0, cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }
theorem legSlotFrame {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} (hw : StructMemWrites (legPtrAt p i) [⟨0, Leg.size⟩] s s') :
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m :=
  let fi := pf.leg hi
  let hfit := fit1 (sp := ⟨0, Leg.size⟩) (n := Leg.size.toNat) (by decide)
  ⟨fun _ hj hne => Leg.read_eq_of_structMemWrites (pf.leg hj).vl fi.vl hfit (legs_disj pf hj hi hne) hw,
   PortfolioHeader.read_eq_of_structMemWrites fi.vp fi.vl hfit fi.pl hw,
   Dex.read_eq_of_structMemWrites fi.vd fi.vl hfit fi.dl hw,
   Market.read_eq_of_structMemWrites fi.vm fi.vl hfit fi.ml hw⟩
def releasable (l : Leg) : Prop :=
  l.active ≠ 0 ∧ l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ l.posPnl = 0 ∧ l.lockedMm = 0
structure ReleaseEffect (p i : Ptr) (s t : SvmState) : Prop where
  clear : releasable (Leg.read s (legPtrAt p i)) → Leg.read t (legPtrAt p i) = zeroLeg
  keep : ¬releasable (Leg.read s (legPtrAt p i)) → t = s
  memory : memEqOutside t.mem s.mem (inSpan (legPtrAt p i) Leg.size)
  stack : t.stackSp = s.stackSp
  slot : t.slot = s.slot
theorem release_effect {p i : Ptr} {s t : SvmState} (valid : SpanValid (legPtrAt p i) Leg.size)
    (run : freeLegIfEmpty p i s = .ok () t) : ReleaseEffect p i s t := by
  unfold freeLegIfEmpty at run
  svm_symexec +split run
  · rw [zeroWordsLoop_eq _ _ _ _ rfl] at run
    obtain ⟨zero, mem, sp⟩ := Leg.zeroInit _ valid run
    exact ⟨fun _ => zero, fun hn => absurd ⟨hc, hc_1.1.1.1, hc_1.1.1.2, hc_1.1.2, hc_1.2⟩ hn,
      mem, sp, HandlerAuto.zeroWords_slot run⟩
  all_goals
    subst hpost
    refine ⟨fun eligible => ?_, fun _ => rfl, memEqOutside_refl _ _, rfl, rfl⟩
    first
    | exact absurd eligible.1 hc
    | exact (hc_1 ⟨⟨⟨eligible.2.1, eligible.2.2.1⟩, eligible.2.2.2.1⟩, eligible.2.2.2.2⟩).elim
theorem wholeLegWrites {p : Ptr} {s t : SvmState} (mem : memEqOutside t.mem s.mem (inSpan p Leg.size)) :
    StructMemWrites p [⟨0, Leg.size⟩] s t :=
  fun _ hx => mem _ fun hw => hx (.inr ⟨_, List.mem_singleton_self _, by simpa [inFieldSpan] using hw⟩)
theorem freeLegIfEmpty_spec {d m p : Ptr} (pf : PFrame d m p) (i : UInt64) (hi : i.toNat < 8)
    (s s' : SvmState) (h : freeLegIfEmpty p i s = .ok () s') :
    StructMemWrites (legPtrAt p i) [⟨0, Leg.size⟩] s s' ∧
    ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0 → Leg.read s' (legPtrAt p i) = zeroLeg) ∧
    (¬ ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0) → s' = s) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m := by
  have release := release_effect (pf.leg hi).vl h
  have writes := wholeLegWrites release.memory
  exact ⟨writes, release.clear, release.keep, legSlotFrame pf hi writes⟩
def VerifyStable : Prop := ∀ (pfl lp fc cur : UInt64) (rl : Bool) (s1 s2 : SvmState),
  verifyLegMktFresh pfl lp fc cur rl s1 = .ok () s2 → MemStackOr s1 s2 (fun _ => False)
def FreshFact (s : SvmState) (p fc cur : UInt64) (rl : Bool) (j : UInt64) : Prop :=
  (Leg.read s (legPtrAt p j)).lastRefreshSlot = cur ∧
  (rl = true → (Leg.read s (legPtrAt p j)).bankruptMark = 0 ∧
    (Leg.read s (legPtrAt p j)).cachedMm ≤ (Leg.read s (legPtrAt p j)).lockedMm) ∧
  (fc ≠ 0 → ∃ s1 s2, verifyLegMktFresh p (legPtrAt p j) fc cur rl s1 = .ok () s2)
private def kb_All (p fc cur : UInt64) (rl : Bool) (idx : UInt64) (s s' : SvmState) : Prop :=
  MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
    (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT → FreshFact s p fc cur rl j
private theorem fresh_step_fin {d m p : Ptr} (pf : PFrame d m p) {fc cur idx : UInt64} {rl : Bool} {s s2 s' : SvmState}
    (h8 : idx.toNat < 8) (hm : MemStackOr s s2 (fun _ => False)) (ih : kb_All p fc cur rl (idx + 1) s2 s')
    (hidx : (Leg.read s (legPtrAt p idx)).active ≠ 0 → (Leg.read s (legPtrAt p idx)).side ≠ SIDE_FLAT →
      FreshFact s p fc cur rl idx) : kb_All p fc cur rl idx s s' := by
  refine ⟨MemStackOr.trans_same hm ih.1, legRange_step h8 hidx fun j hj hj8 => ?_⟩
  simpa only [FreshFact, Leg.read_eq_of_memStackOr (pf.leg hj8).vl hm (fun _ _ h => h)] using ih.2 j hj hj8
private theorem verifyFresh_frame {p lp fc cur : UInt64} {rl : Bool} {s t : SvmState} {f : Unit → SolanaM Unit}
    (stable : VerifyStable) (h : (verifyLegMktFresh p lp fc cur rl >>= f) s = .ok () t) :
    ∃ u, verifyLegMktFresh p lp fc cur rl s = .ok () u ∧ MemStackOr s u (fun _ => False) ∧ f () u = .ok () t := by
  obtain ⟨⟨⟩, u, run, next⟩ := (bind_ok_iff ..).mp h
  exact ⟨u, run, stable p lp fc cur rl s u run, next⟩
theorem checkAllLegsFreshLoop_spec {d m p : Ptr} (pf : PFrame d m p) (hV : VerifyStable) (fc cur idx : UInt64)
    (rl : Bool) (s s' : SvmState) (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
      FreshFact s p fc cur rl j := by
  rw [checkAllLegsFreshLoop] at h
  svm_symexec +split h using [verifyFresh_frame]
  all_goals first
    | exact hpost ▸ ⟨MemStackOr.refl _ _, fun _ hj hj8 => absurd (ge8_of_ge hc) (by omega)⟩
    | exact fresh_step_fin pf (lt8_of_not_ge hc) (by first | assumption | exact MemStackOr.refl _ _)
        (checkAllLegsFreshLoop_spec pf hV fc cur (idx + 1) rl _ s' h) fun _ _ => by
        first
        | contradiction
        | exact ⟨hreq, fun _ => by first | contradiction | exact hreq_1,
            fun _ => by first | contradiction | exact ⟨_, _, hverifyLegMktFresh⟩⟩
termination_by 8 - idx.toNat
end Percolator.Core.Kernels.Specs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Kernels.Specs."
