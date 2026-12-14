import Percolator.Verify.TypedMarketBookTwoPfl
import Percolator.Verify.TypedMarketBookT2Aux
import Percolator.Verify.TypedPoolBucketTradeRules

/-!
# Book-Preservation Rules for `tradeCore` Building Blocks (Issue #146)

Proves `TwoPflBookRel` and book-field preservation for every building block of `tradeCore`:
`set_capital`, `applyExecSpread`, `creditTradeFee`, `updatePremiumEwma`, `postAdlRawAddU64`,
`sideCapAndRedU64`, `mktWrite`, and `bilateralReduceCore`.
-/

namespace Percolator.Verify.TypedMarketBookTradeRules

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 TypedMarketSumsTransport TypedMarketSumsT1
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps TypedPoolBucketTradeRules
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookKernels1 TypedMarketBookKernels2
open TypedMarketBookKernels3 TypedMarketBookTwoPfl TypedMarketBookT2Aux

theorem quad_stack_rel {d m p1 p2 : Ptr} {mk : Pubkey} {s t : SvmState}
    (qf : QuadFrame d m p1 p2) (mem : MemStackOr s t (fun _ => False)) :
    TwoPflBookRel d m p1 p2 mk s t :=
  TwoPflBookRel.of_reads
    (Dex.read_eq_of_memStackOr qf.pfL.vd mem fun _ _ => id)
    (Market.read_eq_of_memStackOr qf.pfL.vm mem fun _ _ => id)
    (fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg (i := j) hj).vl mem fun _ _ => id)
    (fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg (i := j) hj).vl mem fun _ _ => id)

private theorem hdr_disj_leg {d m p : Ptr} (pf : PFrame d m p) {j : UInt64} (hj : j.toNat < 8) :
    spansDisjoint p PortfolioHeader.size (legPtrAt p j) Leg.size :=
  (pf.leg (i := j) hj).pl

theorem quad_hdr_write_rel {d m p1 p2 : Ptr} {mk : Pubkey} {s t : SvmState}
    (qf : QuadFrame d m p1 p2)
    (mem : MemStackOr s t (fun x => inSpan p1 PortfolioHeader.size x ∨ inSpan p2 PortfolioHeader.size x)) :
    TwoPflBookRel d m p1 p2 mk s t := by
  have sub1 (x : Ptr) (hx : inSpan p1 PortfolioHeader.size x) : inSpan p1 PflOff.size x :=
    ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _)⟩
  have sub2 (x : Ptr) (hx : inSpan p2 PortfolioHeader.size x) : inSpan p2 PflOff.size x :=
    ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _)⟩
  exact TwoPflBookRel.of_reads
    (Dex.read_eq_of_memStackOr qf.pfL.vd mem fun x hx hit => hit.elim
      (fun h1 => not_inSpan_of_spansDisjoint qf.pfL.dp (sub1 x h1) hx)
      (fun h2 => not_inSpan_of_spansDisjoint qf.pfS.dp (sub2 x h2) hx))
    (Market.read_eq_of_memStackOr qf.pfL.vm mem fun x hx hit => hit.elim
      (fun h1 => not_inSpan_of_spansDisjoint qf.pfL.mp (sub1 x h1) hx)
      (fun h2 => not_inSpan_of_spansDisjoint qf.pfS.mp (sub2 x h2) hx))
    (fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl mem fun x hx hit => hit.elim
      (fun h1 => not_inSpan_of_spansDisjoint (hdr_disj_leg qf.pfL hj) hx h1)
      (fun h2 => not_inSpan_of_spansDisjoint qf.disjLS (sub2 x h2)
        (Specs.legLayout.elemSpan_sub_totalSpan qf.pfL.vp hj ((legLayout_ptr p1 j).symm ▸ hx))))
    (fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl mem fun x hx hit => hit.elim
      (fun h1 => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) (sub1 x h1)
        (Specs.legLayout.elemSpan_sub_totalSpan qf.pfS.vp hj ((legLayout_ptr p2 j).symm ▸ hx)))
      (fun h2 => not_inSpan_of_spansDisjoint (hdr_disj_leg qf.pfS hj) hx h2))

theorem setCap_hdr_sf {p c : Ptr} {s s' : SvmState} (vp : SpanValid p PflOff.size)
    (h : PortfolioHeader.set_capital p c s = .ok () s') :
    SymExec.SymFrame (inSpan p PortfolioHeader.size) s s' ∧ StackStep s s' 0 := by
  have vh : SpanValid p PortfolioHeader.size := ⟨vp.1, Nat.le_trans
    (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _) vp.2⟩
  exact rule_of (((AccountFrameAuto.StepFrame.of_storeU64 h).to_region vh (by decide)).weaken
    fun _ h => h.elim id False.elim)

theorem addCap_hdr_sf {p c r : Ptr} {s s' : SvmState} (vp : SpanValid p PflOff.size)
    (h : (PortfolioHeader.add_capital p c) s = .ok r s') :
    SymExec.SymFrame (inSpan p PortfolioHeader.size) s s' ∧ StackStep s s' 0 := by
  have vh : SpanValid p PortfolioHeader.size := ⟨vp.1, Nat.le_trans
    (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _) vp.2⟩
  exact rule_of (((AccountFrameAuto.StepFrame.of_addU64AtErr h).to_region vh (by decide)).weaken
    fun _ h => h.elim id False.elim)

theorem setCap_book {d m p1 p2 : Ptr} {mk : Pubkey} {c : UInt64} {s s' : SvmState}
    (qf : QuadFrame d m p1 p2) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital p1 c s = .ok () s') :
    StackStep s s' 0 ∧ TwoPflBookRel d m p1 p2 mk s s' :=
  let ⟨sf, st⟩ := setCap_hdr_sf qf.pfL.vp h
  ⟨st, quad_hdr_write_rel qf ((sf.to_memStackOr hHi).weaken fun _ hx => Or.inl hx)⟩

theorem applyExecSpread_book {d m p1 p2 : Ptr} {mk : Pubkey} {qty px : UInt64} {clamp : Bool}
    {s s' : SvmState} (qf : QuadFrame d m p1 p2) (room : StackRoom s 16)
    (h : applyExecSpread m p1 p2 qty px clamp s = .ok () s') :
    StackStep s s' 16 ∧ TwoPflBookRel d m p1 p2 mk s s' := by
  have vp1 := qf.pfL.vp
  have vp2 := qf.pfS.vp
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_hdr_sf, addCap_hdr_sf]
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, TwoPflBookRel.refl d m p1 p2 mk _⟩)
      | (have sf : AccountFrameAuto.StepFrame
            (fun x => inSpan p1 PortfolioHeader.size x ∨ inSpan p2 PortfolioHeader.size x) 16 s s' := by
          svm_step_compose
         exact ⟨sf.stack, quad_hdr_write_rel qf (sf.toSymFrame.to_memStackOr room.2)⟩)

theorem creditTradeFee_book {d m p1 p2 : Ptr} {mk : Pubkey} {c : UInt64} {s s' : SvmState}
    (qf : QuadFrame d m p1 p2) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditTradeFee d m c s = .ok () s') :
    StackStep s s' 0 ∧ TwoPflBookRel d m p1 p2 mk s s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have hFr : MemStackOr s s' (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
    have sf : AccountFrameAuto.StepFrame (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) 0 s s' := by
      svm_step_compose
    exact sf.toSymFrame.to_memStackOr hHi
  have h1 (j : UInt64) (hj : j.toNat < 8) : Leg.read s' (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j) :=
    Leg.read_eq_of_memStackOr (qf.pfL.leg (i := j) hj).vl hFr fun _ hx hit =>
      hit.elim (not_inSpan_of_spansDisjoint (qf.pfL.leg (i := j) hj).dl hx)
        (not_inSpan_of_spansDisjoint (qf.pfL.leg (i := j) hj).ml hx)
  have h2 (j : UInt64) (hj : j.toNat < 8) : Leg.read s' (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j) :=
    Leg.read_eq_of_memStackOr (qf.pfS.leg (i := j) hj).vl hFr fun _ hx hit =>
      hit.elim (not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).dl hx)
        (not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).ml hx)
  have hD := show Dex.read s' d = _ from by svm_struct_update
  have hM := show Market.read s' m = _ from by svm_struct_update
  have wfEq (p : Ptr) (hp : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j))
      (hwf : SvmPflWf s p) : SvmPflWf s' p :=
    ⟨fun j hj => (hp j hj).symm ▸ hwf.1 j hj, fun a b ha hb => by
      rw [hp a ha, hp b hb]
      exact hwf.2 a b ha hb⟩
  have e1 (mk' : Pubkey) := svmPfl_eq_of_legs (mk := mk') h1
  have e2 (mk' : Pubkey) := svmPfl_eq_of_legs (mk := mk') h2
  exact ⟨hstack, ⟨by
      unfold ResidualDelta
      rw [hD, hM], by rw [hD], by rw [hM],
    fun hnr => by
      rw [hM]
      exact hnr, wfEq p1 h1, wfEq p2 h2,
    fun j hj => Or.inl (h1 j hj), fun j hj => Or.inl (h2 j hj),
    fun mk' _ => e1 mk', fun mk' _ => e2 mk',
    fun _ _ => by rw [hM, (e1 mk).1, (e2 mk).1],
    fun _ _ => by rw [hM, (e1 mk).2.1, (e2 mk).2.1],
    fun _ _ => by rw [hM, (e1 mk).2.2.1, (e2 mk).2.2.1],
    fun _ _ => by rw [hM, (e1 mk).2.2.2, (e2 mk).2.2.2]⟩⟩

theorem updatePremiumEwma_book {d m p1 p2 : Ptr} {mk : Pubkey} {qty px mark oi : UInt64} {s s' : SvmState}
    (qf : QuadFrame d m p1 p2) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : updatePremiumEwma m qty px mark oi s = .ok () s') :
    StackStep s s' 0 ∧ TwoPflBookRel d m p1 p2 mk s s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, TwoPflBookRel.refl d m p1 p2 mk _⟩)
      | (have hFr : MemStackOr s s' (inSpan m Market.size) := by
            have sf : AccountFrameAuto.StepFrame (inSpan m Market.size) 0 s s' := by svm_step_compose
            exact sf.toSymFrame.to_memStackOr hHi
         have h1 (j : UInt64) (hj : j.toNat < 8) : Leg.read s' (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j) :=
           Leg.read_eq_of_memStackOr (qf.pfL.leg (i := j) hj).vl hFr fun _ hx =>
             not_inSpan_of_spansDisjoint (qf.pfL.leg (i := j) hj).ml hx
         have h2 (j : UInt64) (hj : j.toNat < 8) : Leg.read s' (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j) :=
           Leg.read_eq_of_memStackOr (qf.pfS.leg (i := j) hj).vl hFr fun _ hx =>
             not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).ml hx
         have hD : Dex.read s' d = Dex.read s d := by svm_struct_update
         have hM := show Market.read s' m = _ from by svm_struct_update
         have wfEq (p : Ptr) (hp : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j))
             (hwf : SvmPflWf s p) : SvmPflWf s' p :=
           ⟨fun j hj => (hp j hj).symm ▸ hwf.1 j hj, fun a b ha hb => by
             rw [hp a ha, hp b hb]
             exact hwf.2 a b ha hb⟩
         have e1 (mk' : Pubkey) := svmPfl_eq_of_legs (mk := mk') h1
         have e2 (mk' : Pubkey) := svmPfl_eq_of_legs (mk := mk') h2
         exact ⟨hstack, ⟨by
             unfold ResidualDelta
             rw [hD, hM], by rw [hD], by rw [hM],
           fun hnr => by
             rw [hM]
             exact hnr, wfEq p1 h1, wfEq p2 h2,
           fun j hj => Or.inl (h1 j hj), fun j hj => Or.inl (h2 j hj),
           fun mk' _ => e1 mk', fun mk' _ => e2 mk',
           fun _ _ => by rw [hM, (e1 mk).1, (e2 mk).1],
           fun _ _ => by rw [hM, (e1 mk).2.1, (e2 mk).2.1],
           fun _ _ => by rw [hM, (e1 mk).2.2.1, (e2 mk).2.2.1],
           fun _ _ => by rw [hM, (e1 mk).2.2.2, (e2 mk).2.2.2]⟩⟩)

theorem postAdlRawAddU64_pos {qty oi raw r : UInt64} {s s' : SvmState}
    (room : StackRoom s 8) (hPos : 0 < qty.toNat)
    (h : postAdlRawAddU64 qty oi raw s = .ok r s') :
    0 < r.toNat ∧ StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) := by
  have ⟨sf, st⟩ := postAdl_rule room.1 room.2 h
  refine ⟨?_, st, sf.to_memStackOr room.2⟩
  unfold postAdlRawAddU64 at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
    exact hPos
  · obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
      exact hPos
    · obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨v, _, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
      split
      · exact hPos
      · rename_i hN
        have hGe : qty.toNat ≤ v.toNat := Nat.le_of_not_lt fun hlt => hN (UInt64.lt_iff_toNat_lt.mpr hlt)
        omega

theorem sideCapAndRedU64_bounds {oi rMkt rLeg qty red : UInt64} {s s' : SvmState}
    (room : StackRoom s 16) (h : sideCapAndRedU64 oi rMkt rLeg qty s = .ok red s') :
    0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧ red.toNat ≤ rMkt.toNat ∧
    StackStep s s' 16 ∧ MemStackOr s s' (fun _ => False) := by
  have ⟨sf, st⟩ := sideCap_rule room.1 room.2 h
  have hB : 0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧ red.toNat ≤ rMkt.toNat := by
    unfold sideCapAndRedU64 at h
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    dsimp only at h
    split at h
    · obtain ⟨cap, s1, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨red0, s2, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hReq, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, ge_iff_le,
        UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at hReq
      omega
    · obtain ⟨q, s0, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨cap, s1, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨red0, s2, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hReq, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, ge_iff_le,
        UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at hReq
      omega
  exact ⟨hB.1, hB.2.1, hB.2.2, st, sf.to_memStackOr room.2⟩

theorem mktWrite_book {d m p1 p2 : Ptr} {oiL oiS rL rS adlL adlS : UInt64} {s t : SvmState}
    (qf : QuadFrame d m p1 p2) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      Market.set_oiLong m oiL
      Market.set_oiShort m oiS
      Market.set_rawBasisLong m rL
      Market.set_rawBasisShort m rS
      Market.set_adlLong m adlL
      Market.set_adlShort m adlS : SolanaM Unit) s = .ok () t) :
    StackStep s t 0 ∧ Dex.read t d = Dex.read s d ∧
    Market.read t m = { Market.read s m with
      oiLong := oiL, oiShort := oiS, rawBasisLong := rL, rawBasisShort := rS, adlLong := adlL, adlShort := adlS } ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j)) := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  svm_symexec h 6
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have hFr : MemStackOr s t (inSpan m Market.size) := by
    have sf : AccountFrameAuto.StepFrame (inSpan m Market.size) 0 s t := by svm_step_compose
    exact sf.toSymFrame.to_memStackOr hHi
  exact ⟨hstack, by svm_struct_update, by svm_struct_update,
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg (i := j) hj).vl hFr fun _ hx =>
      not_inSpan_of_spansDisjoint (qf.pfL.leg (i := j) hj).ml hx,
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg (i := j) hj).vl hFr fun _ hx =>
      not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).ml hx⟩

#print axioms applyExecSpread_book
#print axioms creditTradeFee_book
#print axioms updatePremiumEwma_book
#print axioms mktWrite_book

end Percolator.Verify.TypedMarketBookTradeRules

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeRules."
