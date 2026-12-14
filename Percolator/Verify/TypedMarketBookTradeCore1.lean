import Percolator.Verify.TypedMarketBookTradeRules

/-!
# `tradeCore` Book Helpers and Mode 0 (`open_book`) (Issue #146)

Defines `MktKeyOk`, `BookReadPres`, `SvmPflHalfWf`, cross-portfolio frame helpers for
`findOrAllocLegSlot`/`settleAndRefreshLeg`/`creditLegRaw`/`debitLegRaw`/`freeLegIfEmpty`,
and proves `open_book` for `tradeCore` (`mode = 0`).
-/

namespace Percolator.Verify.TypedMarketBookTradeCore1

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 TypedMarketSumsTransport TypedMarketSumsT1
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps TypedPoolBucketTradeRules
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookKernels1 TypedMarketBookKernels2
open TypedMarketBookKernels3 TypedMarketBookTwoPfl TypedMarketBookT2Aux TypedMarketBookTradeRules

structure MktKeyOk (d m p1 p2 key : Ptr) (mk : Pubkey) (s : SvmState) : Prop where
  valid : SpanValid key 32
  disjD : spansDisjoint key 32 d Dex.size
  disjM : spansDisjoint key 32 m Market.size
  disj1 : spansDisjoint key 32 p1 PflOff.size
  disj2 : spansDisjoint key 32 p2 PflOff.size
  val : readPubkey s key = mk

theorem MktKeyOk.swap {d m p1 p2 key : Ptr} {mk : Pubkey} {s : SvmState}
    (h : MktKeyOk d m p1 p2 key mk s) : MktKeyOk d m p2 p1 key mk s :=
  ⟨h.valid, h.disjD, h.disjM, h.disj2, h.disj1, h.val⟩

theorem MktKeyOk.of_quadWall {d m p1 p2 key : Ptr} {mk : Pubkey} {s t : SvmState}
    (h : MktKeyOk d m p1 p2 key mk s) (mem : MemStackOr s t (QuadWall d m p1 p2)) :
    MktKeyOk d m p1 p2 key mk t := by
  refine ⟨h.valid, h.disjD, h.disjM, h.disj1, h.disj2, ?_⟩
  refine (readPubkey_eq_of_memEqRange (Nat.le_of_lt h.valid.2) fun x hx => ?_).trans h.val
  refine mem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans h.valid.1 hx.1), fun hit => ?_⟩)
  rcases hit with hd | hm | h1 | h2
  · exact not_inSpan_of_spansDisjoint h.disjD hd hx
  · exact not_inSpan_of_spansDisjoint h.disjM hm hx
  · exact not_inSpan_of_spansDisjoint h.disj1 h1 hx
  · exact not_inSpan_of_spansDisjoint h.disj2 h2 hx

theorem MktKeyOk.of_triWall1 {d m p1 p2 key : Ptr} {mk : Pubkey} {s t : SvmState}
    (h : MktKeyOk d m p1 p2 key mk s) (mem : MemStackOr s t (TriWall d m p1)) :
    MktKeyOk d m p1 p2 key mk t :=
  h.of_quadWall (mem.weaken fun _ hx => by
    rcases hx with hd | hm | h1
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (Or.inl h1)))

theorem MktKeyOk.of_stack {d m p1 p2 key : Ptr} {mk : Pubkey} {s t : SvmState}
    (h : MktKeyOk d m p1 p2 key mk s) (mem : MemStackOr s t (fun _ => False)) :
    MktKeyOk d m p1 p2 key mk t :=
  h.of_quadWall (mem.weaken fun _ => False.elim)

theorem MktKeyOk.of_pfl1 {d m p1 p2 key : Ptr} {mk : Pubkey} {s t : SvmState}
    (h : MktKeyOk d m p1 p2 key mk s) (mem : MemStackOr s t (inSpan p1 PflOff.size)) :
    MktKeyOk d m p1 p2 key mk t :=
  h.of_quadWall (mem.weaken fun _ hx => Or.inr (Or.inr (Or.inl hx)))

/-- Preservation of all book-relevant fields of `(d, m, p1, p2)`. -/
structure BookReadPres (d m p1 p2 : Ptr) (s t : SvmState) : Prop where
  res : ResidualDelta s t d m
  nextId : (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId
  mid : (Market.read t m).marketId = (Market.read s m).marketId
  status : (Market.read t m).status = (Market.read s m).status
  pool : (Market.read t m).realizedPool = (Market.read s m).realizedPool
  rawL : (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong
  rawS : (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort
  actL : (Market.read t m).activeLegs = (Market.read s m).activeLegs
  pnl : (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl
  legs1 : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j)
  legs2 : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j)

theorem BookReadPres.refl (d m p1 p2 : Ptr) (s : SvmState) : BookReadPres d m p1 p2 s s :=
  ⟨ResidualDelta.of_reads rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem BookReadPres.trans {d m p1 p2 : Ptr} {s u t : SvmState}
    (a : BookReadPres d m p1 p2 s u) (b : BookReadPres d m p1 p2 u t) : BookReadPres d m p1 p2 s t :=
  ⟨a.res.trans b.res, b.nextId.trans a.nextId, b.mid.trans a.mid, b.status.trans a.status,
    b.pool.trans a.pool, b.rawL.trans a.rawL, b.rawS.trans a.rawS, b.actL.trans a.actL, b.pnl.trans a.pnl,
    fun j hj => (b.legs1 j hj).trans (a.legs1 j hj), fun j hj => (b.legs2 j hj).trans (a.legs2 j hj)⟩

theorem BookReadPres.swap {d m p1 p2 : Ptr} {s t : SvmState}
    (a : BookReadPres d m p1 p2 s t) : BookReadPres d m p2 p1 s t :=
  ⟨a.res, a.nextId, a.mid, a.status, a.pool, a.rawL, a.rawS, a.actL, a.pnl, a.legs2, a.legs1⟩

theorem BookReadPres.of_stack {d m p1 p2 : Ptr} {s t : SvmState}
    (qf : QuadFrame d m p1 p2) (mem : MemStackOr s t (fun _ => False)) : BookReadPres d m p1 p2 s t := by
  have hd := Dex.read_eq_of_memStackOr qf.pfL.vd mem fun _ _ => id
  have hm := Market.read_eq_of_memStackOr qf.pfL.vm mem fun _ _ => id
  exact ⟨ResidualDelta.of_reads hd hm, congrArg Dex.nextMarketId hd, congrArg Market.marketId hm,
    congrArg Market.status hm, congrArg Market.realizedPool hm, congrArg Market.rawBasisLong hm,
    congrArg Market.rawBasisShort hm, congrArg Market.activeLegs hm, congrArg Market.totalPosPnl hm,
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg (i := j) hj).vl mem fun _ _ => id,
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg (i := j) hj).vl mem fun _ _ => id⟩

theorem BookReadPres.of_hdrs {d m p1 p2 : Ptr} {s t : SvmState} (qf : QuadFrame d m p1 p2)
    (mem : MemStackOr s t (fun x => inSpan p1 PortfolioHeader.size x ∨ inSpan p2 PortfolioHeader.size x)) :
    BookReadPres d m p1 p2 s t := by
  have sub1 (x : Ptr) (hx : inSpan p1 PortfolioHeader.size x) : inSpan p1 PflOff.size x :=
    ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _)⟩
  have sub2 (x : Ptr) (hx : inSpan p2 PortfolioHeader.size x) : inSpan p2 PflOff.size x :=
    ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _)⟩
  have hd := Dex.read_eq_of_memStackOr qf.pfL.vd mem fun x hx hit => hit.elim
    (fun h1 => not_inSpan_of_spansDisjoint qf.pfL.dp (sub1 x h1) hx)
    (fun h2 => not_inSpan_of_spansDisjoint qf.pfS.dp (sub2 x h2) hx)
  have hm := Market.read_eq_of_memStackOr qf.pfL.vm mem fun x hx hit => hit.elim
    (fun h1 => not_inSpan_of_spansDisjoint qf.pfL.mp (sub1 x h1) hx)
    (fun h2 => not_inSpan_of_spansDisjoint qf.pfS.mp (sub2 x h2) hx)
  exact ⟨ResidualDelta.of_reads hd hm, congrArg Dex.nextMarketId hd, congrArg Market.marketId hm,
    congrArg Market.status hm, congrArg Market.realizedPool hm, congrArg Market.rawBasisLong hm,
    congrArg Market.rawBasisShort hm, congrArg Market.activeLegs hm, congrArg Market.totalPosPnl hm,
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg (i := j) hj).vl mem fun x hx hit => hit.elim
      (fun h1 => not_inSpan_of_spansDisjoint (qf.pfL.leg (i := j) hj).pl hx h1)
      (fun h2 => not_inSpan_of_spansDisjoint qf.disjLS (sub2 x h2)
        (Specs.legLayout.elemSpan_sub_totalSpan qf.pfL.vp hj ((legLayout_ptr p1 j).symm ▸ hx))),
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg (i := j) hj).vl mem fun x hx hit => hit.elim
      (fun h1 => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) (sub1 x h1)
        (Specs.legLayout.elemSpan_sub_totalSpan qf.pfS.vp hj ((legLayout_ptr p2 j).symm ▸ hx)))
      (fun h2 => not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).pl hx h2)⟩

theorem BookReadPres.to_twoPfl {d m p1 p2 : Ptr} {mk : Pubkey} {s t : SvmState}
    (h : BookReadPres d m p1 p2 s t) : TwoPflBookRel d m p1 p2 mk s t := by
  have wfEq (p : Ptr) (hp : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
      (hwf : SvmPflWf s p) : SvmPflWf t p :=
    ⟨fun j hj => (hp j hj).symm ▸ hwf.1 j hj, fun a b ha hb => by
      rw [hp a ha, hp b hb]
      exact hwf.2 a b ha hb⟩
  have e1 := svmPfl_eq_of_legs (mk := mk) h.legs1
  have e2 := svmPfl_eq_of_legs (mk := mk) h.legs2
  exact ⟨h.res, h.nextId, h.mid, fun hnr => h.status.symm ▸ hnr,
    wfEq p1 h.legs1, wfEq p2 h.legs2,
    fun j hj => Or.inl (h.legs1 j hj), fun j hj => Or.inl (h.legs2 j hj),
    fun mk' _ => svmPfl_eq_of_legs (mk := mk') h.legs1,
    fun mk' _ => svmPfl_eq_of_legs (mk := mk') h.legs2,
    fun _ _ => by rw [h.rawL, e1.1, e2.1],
    fun _ _ => by rw [h.rawS, e1.2.1, e2.2.1],
    fun _ _ => by rw [h.actL, e1.2.2.1, e2.2.2.1],
    fun _ _ => by rw [h.pnl, e1.2.2.2, e2.2.2.2]⟩

theorem BookReadPres.of_spread {d m p1 p2 : Ptr} {qty px : UInt64} {clamp : Bool} {s s' : SvmState}
    (qf : QuadFrame d m p1 p2) (room : StackRoom s 16)
    (h : applyExecSpread m p1 p2 qty px clamp s = .ok () s') :
    StackStep s s' 16 ∧ BookReadPres d m p1 p2 s s' := by
  have vp1 := qf.pfL.vp
  have vp2 := qf.pfS.vp
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_hdr_sf, addCap_hdr_sf]
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, BookReadPres.refl d m p1 p2 _⟩)
      | (have sf : AccountFrameAuto.StepFrame
            (fun x => inSpan p1 PortfolioHeader.size x ∨ inSpan p2 PortfolioHeader.size x) 16 s s' := by
          svm_step_compose
         exact ⟨sf.stack, BookReadPres.of_hdrs qf (sf.toSymFrame.to_memStackOr room.2)⟩)

theorem BookReadPres.of_setCap {d m p1 p2 : Ptr} {c : UInt64} {s s' : SvmState}
    (qf : QuadFrame d m p1 p2) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital p1 c s = .ok () s') :
    StackStep s s' 0 ∧ BookReadPres d m p1 p2 s s' :=
  let ⟨sf, st⟩ := setCap_hdr_sf qf.pfL.vp h
  ⟨st, BookReadPres.of_hdrs qf ((sf.to_memStackOr hHi).weaken fun _ hx => Or.inl hx)⟩

theorem BookReadPres.of_creditFee {d m p1 p2 : Ptr} {c : UInt64} {s s' : SvmState}
    (qf : QuadFrame d m p1 p2) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditTradeFee d m c s = .ok () s') :
    StackStep s s' 0 ∧ BookReadPres d m p1 p2 s s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have hFr : MemStackOr s s' (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
    have sf : AccountFrameAuto.StepFrame (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) 0 s s' := by
      svm_step_compose
    exact sf.toSymFrame.to_memStackOr hHi
  have hD := show Dex.read s' d = _ from by svm_struct_update
  have hM := show Market.read s' m = _ from by svm_struct_update
  exact ⟨hstack, ⟨by
      unfold ResidualDelta
      rw [hD, hM], by rw [hD], by rw [hM], by rw [hM], by rw [hM],
    by rw [hM], by rw [hM], by rw [hM], by rw [hM],
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg (i := j) hj).vl hFr fun _ hx hit =>
      hit.elim (not_inSpan_of_spansDisjoint (qf.pfL.leg (i := j) hj).dl hx)
        (not_inSpan_of_spansDisjoint (qf.pfL.leg (i := j) hj).ml hx),
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg (i := j) hj).vl hFr fun _ hx hit =>
      hit.elim (not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).dl hx)
        (not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).ml hx)⟩⟩

theorem BookReadPres.of_premium {d m p1 p2 : Ptr} {qty px mark oi : UInt64} {s s' : SvmState}
    (qf : QuadFrame d m p1 p2) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : updatePremiumEwma m qty px mark oi s = .ok () s') :
    StackStep s s' 0 ∧ BookReadPres d m p1 p2 s s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, BookReadPres.refl d m p1 p2 _⟩)
      | (have hFr : MemStackOr s s' (inSpan m Market.size) := by
            have sf : AccountFrameAuto.StepFrame (inSpan m Market.size) 0 s s' := by svm_step_compose
            exact sf.toSymFrame.to_memStackOr hHi
         have hD : Dex.read s' d = Dex.read s d := by svm_struct_update
         have hM := show Market.read s' m = _ from by svm_struct_update
         exact ⟨hstack, ⟨by
             unfold ResidualDelta
             rw [hD, hM], by rw [hD], by rw [hM], by rw [hM],
           by rw [hM], by rw [hM], by rw [hM], by rw [hM], by rw [hM],
           fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg (i := j) hj).vl hFr fun _ hx =>
             not_inSpan_of_spansDisjoint (qf.pfL.leg (i := j) hj).ml hx,
           fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg (i := j) hj).vl hFr fun _ hx =>
             not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).ml hx⟩⟩)

theorem quad_triWall_other {d m p1 p2 : Ptr} {s t : SvmState} (qf : QuadFrame d m p1 p2)
    (mem : MemStackOr s t (TriWall d m p1)) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j) :=
  fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg (i := j) hj).vl mem fun x hx hit => by
    rcases hit with hd | hm | h1
    · exact not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).dl hx hd
    · exact not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).ml hx hm
    · exact not_inSpan_of_spansDisjoint qf.disjLS
        (Specs.legLayout.elemSpan_sub_totalSpan qf.pfS.vp hj ((legLayout_ptr p2 j).symm ▸ hx)) h1

theorem quad_pfl1_other {d m p1 p2 : Ptr} {s t : SvmState} (qf : QuadFrame d m p1 p2)
    (mem : MemStackOr s t (inSpan p1 PflOff.size)) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j) :=
  quad_triWall_other qf (mem.weaken fun _ hx => Or.inr (Or.inr hx))

theorem quad_rawLeg_other {d m p1 p2 i raw cur : Ptr} {side : Option UInt8} {s t : SvmState}
    (qf : QuadFrame d m p1 p2) (hi : i.toNat < 8) (room : StackRoom s 40)
    (h : TypedKernelInvPfl.rawLegOp m p1 i raw cur side s = .ok () t) :
    StackStep s t 40 ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j) :=
  let sf := TypedKernelInvPfl.rawLeg_frame qf.pfL hi room h
  ⟨sf.stack, quad_triWall_other qf ((sf.toSymFrame.to_memStackOr room.2).weaken fun _ hx =>
    hx.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))⟩

#print axioms BookReadPres.of_spread
#print axioms BookReadPres.of_creditFee
#print axioms BookReadPres.of_premium
#print axioms quad_rawLeg_other

end Percolator.Verify.TypedMarketBookTradeCore1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCore1."
