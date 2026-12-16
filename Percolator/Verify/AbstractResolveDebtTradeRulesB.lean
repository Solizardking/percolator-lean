import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtTradeRules

/-!
# Kernel-Level `TradeDebtStep` Rules (Issue #158)

Lifts `applyExecSpread`, `creditTradeFee`, `updatePremiumEwma`, `requirePortfolioIm`,
`findOrAllocLegSlot`, `settleAndRefreshLeg`, and `freeLegIfEmpty` to `TradeDebtStep`.
-/

namespace Percolator.Verify.AbstractResolveDebtTradeRulesB

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta AbstractResolveDebtTradeRules

private theorem ofNat_lt8' {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [UInt64.toNat_ofNat_of_lt' (by
    change j < 2 ^ 64
    omega)]
  exact hj

private theorem not_stack_of_valid {p sz x : Ptr} (v : SpanValid p sz) (hx : inSpan p sz x) :
    ¬ x.toNat < STACK_MEM_HI.toNat := by
  have h1 : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h2 := v.1
  unfold inSpan at hx
  omega

private theorem disj_not_both {a sa b sb x : Ptr} (d : spansDisjoint a sa b sb)
    (ha : inSpan a sa x) (hb : inSpan b sb x) : False :=
  not_inSpan_of_spansDisjoint d hb ha

theorem legs_eq_of_memStackOr_avoid {d m p : Ptr} (pf : PFrame d m p) {W : Ptr → Prop} {s t : SvmState}
    (mem : MemStackOr s t W) (avoid : ∀ x, W x → ¬ inSpan p PflOff.size x) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := fun j hj =>
  Leg.read_eq_of_mem_agree (pf.leg hj).vl fun x hx =>
    (mem x (not_or.mpr ⟨not_stack_of_valid (pf.leg hj).vl hx, fun hw =>
      avoid x hw (legLayout.elemSpan_sub_totalSpan pf.vp hj ((legLayout_ptr p j).symm ▸ hx))⟩)).symm

theorem mkt_eq_of_memStackOr_avoid {d m p : Ptr} (pf : PFrame d m p) {W : Ptr → Prop} {s t : SvmState}
    (mem : MemStackOr s t W) (avoid : ∀ x, W x → ¬ inSpan m Market.size x) :
    Market.read t m = Market.read s m :=
  Market.read_eq_of_mem_agree pf.vm fun x hx =>
    (mem x (not_or.mpr ⟨not_stack_of_valid pf.vm hx, fun hw => avoid x hw hx⟩)).symm

theorem legs_eq_of_memStackOr_hdr {d m p : Ptr} (pf : PFrame d m p) {W : Ptr → Prop} {s t : SvmState}
    (mem : MemStackOr s t W)
    (avoid : ∀ x, W x → ∀ j : UInt64, j.toNat < 8 → ¬ inSpan (legPtrAt p j) Leg.size x) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := fun j hj =>
  Leg.read_eq_of_mem_agree (pf.leg hj).vl fun x hx =>
    (mem x (not_or.mpr ⟨not_stack_of_valid (pf.leg hj).vl hx, fun hw => avoid x hw j hj hx⟩)).symm

theorem hdr_disj_leg {d m p : Ptr} (pf : PFrame d m p) {j : UInt64} (hj : j.toNat < 8) {x : Ptr}
    (hHdr : inSpan p PortfolioHeader.size x) (hLeg : inSpan (legPtrAt p j) Leg.size x) : False :=
  disj_not_both (pf.leg hj).pl hHdr hLeg

theorem stack_debt_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : SymExec.SymFrame (fun _ => False) s t) : TradeDebtStep pid c mk m pL pS s t := by
  have mem := f.to_memStackOr hHi
  exact TradeDebtStep.of_pres
    (mkt_eq_of_memStackOr_avoid qf.pfL mem (fun _ h => h.elim) ▸ mktDebtFieldsEq_refl _)
    (legs_eq_of_memStackOr_avoid qf.pfL mem (fun _ h => h.elim))
    (legs_eq_of_memStackOr_avoid qf.pfS mem (fun _ h => h.elim)) f.spLe

private theorem hdr_sub_pfl {p x : Ptr} (vp : SpanValid p PflOff.size)
    (hx : inSpan p PortfolioHeader.size x) : inSpan p PflOff.size x :=
  vp.inSpan_sub (off := 0) (w := PortfolioHeader.size) (by decide) (by simpa only [UInt64.add_zero] using hx)

theorem spread_debt_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {qty px : UInt64} {clamp : Bool} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 16)
    (h : applyExecSpread m pL pS qty px clamp s = .ok () t) :
    StackStep s t 16 ∧ TradeDebtStep pid c mk m pL pS s t := by
  have hHi := room.2
  have vpL := qf.pfL.vp
  have vpS := qf.pfS.vp
  have vhL : SpanValid pL PortfolioHeader.size :=
    ⟨vpL.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) vpL.2⟩
  have vhS : SpanValid pS PortfolioHeader.size :=
    ⟨vpS.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) vpS.2⟩
  unfold applyExecSpread PortfolioHeader.add_capital at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, TradeDebtStep.refl _ _ _ _ _ _ _⟩)
      | (have fr : SymExec.SymFrame (fun x => inSpan pL PortfolioHeader.size x ∨ inSpan pS PortfolioHeader.size x)
             s t := by svm_frame_close
         have mem := fr.to_memStackOr hHi
         exact ⟨KernelSpecs.stackStep_mono hstack (by omega), TradeDebtStep.of_pres
           (mkt_eq_of_memStackOr_avoid qf.pfL mem (fun x hx hm => hx.elim
             (fun h1 => disj_not_both qf.pfL.mp hm (hdr_sub_pfl vpL h1))
             (fun h2 => disj_not_both qf.pfS.mp hm (hdr_sub_pfl vpS h2))) ▸ mktDebtFieldsEq_refl _)
           (legs_eq_of_memStackOr_hdr qf.pfL mem fun x hx j hj hleg => hx.elim
             (fun h1 => hdr_disj_leg qf.pfL hj h1 hleg)
             (fun h2 => disj_not_both qf.disjLS
               (legLayout.elemSpan_sub_totalSpan vpL hj ((legLayout_ptr pL j).symm ▸ hleg)) (hdr_sub_pfl vpS h2)))
           (legs_eq_of_memStackOr_hdr qf.pfS mem fun x hx j hj hleg => hx.elim
             (fun h1 => disj_not_both qf.disjLS (hdr_sub_pfl vpL h1)
               (legLayout.elemSpan_sub_totalSpan vpS hj ((legLayout_ptr pS j).symm ▸ hleg)))
             (fun h2 => hdr_disj_leg qf.pfS hj h2 hleg))
           fr.spLe⟩)

theorem setCap_debt_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr} {val : UInt64}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital pL val s = .ok () t) :
    StackStep s t 0 ∧ TradeDebtStep pid c mk m pL pS s t := by
  have vhL : SpanValid pL PortfolioHeader.size :=
    ⟨qf.pfL.vp.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) qf.pfL.vp.2⟩
  svm_symexec h
  have fr : SymExec.SymFrame (inSpan pL PortfolioHeader.size) s t := by svm_frame_close
  have mem := fr.to_memStackOr hHi
  have hM : Market.read t m = Market.read s m := mkt_eq_of_memStackOr_avoid qf.pfL mem fun x hx hm =>
    disj_not_both qf.pfL.mp hm (hdr_sub_pfl qf.pfL.vp hx)
  have hLL := legs_eq_of_memStackOr_hdr qf.pfL mem fun x hx j hj => hdr_disj_leg qf.pfL hj hx
  have hLS := legs_eq_of_memStackOr_avoid qf.pfS mem fun x hx hsp =>
    disj_not_both qf.disjLS (hdr_sub_pfl qf.pfL.vp hx) hsp
  exact ⟨hstack, TradeDebtStep.of_pres (hM ▸ mktDebtFieldsEq_refl _) hLL hLS hstack.2⟩

theorem fee_debt_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr} {tot : UInt64}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditTradeFee d m tot s = .ok () t) :
    StackStep s t 0 ∧ TradeDebtStep pid c mk m pL pS s t := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have mem : MemStackOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
    have f : SymExec.SymFrame (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) s t := by svm_frame_close
    exact f.to_memStackOr hHi
  have hLL := legs_eq_of_memStackOr_avoid qf.pfL mem fun x hx hp =>
    hx.elim (fun hd => disj_not_both qf.pfL.dp hd hp) (fun hm => disj_not_both qf.pfL.mp hm hp)
  have hLS := legs_eq_of_memStackOr_avoid qf.pfS mem fun x hx hp =>
    hx.elim (fun hd => disj_not_both qf.pfS.dp hd hp) (fun hm => disj_not_both qf.pfS.mp hm hp)
  refine ⟨hstack, TradeDebtStep.of_pres ?_ hLL hLS hstack.2⟩
  rw [show Market.read t m = _ from by svm_struct_update]
  exact ⟨MktPosFieldsEq.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem premium_debt_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {qty px mark oi : UInt64} {s t : SvmState} (qf : QuadFrame d m pL pS)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : updatePremiumEwma m qty px mark oi s = .ok () t) :
    StackStep s t 0 ∧ TradeDebtStep pid c mk m pL pS s t := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, TradeDebtStep.refl _ _ _ _ _ _ _⟩)
      | (have mem : MemStackOr s t (inSpan m Market.size) := by
           have f : SymExec.SymFrame (inSpan m Market.size) s t := by svm_frame_close
           exact f.to_memStackOr hHi
         have hLL := legs_eq_of_memStackOr_avoid qf.pfL mem fun x hm hp => disj_not_both qf.pfL.mp hm hp
         have hLS := legs_eq_of_memStackOr_avoid qf.pfS mem fun x hm hp => disj_not_both qf.pfS.mp hm hp
         refine ⟨hstack, TradeDebtStep.of_pres ?_ hLL hLS hstack.2⟩
         rw [show Market.read t m = _ from by svm_struct_update]
         exact ⟨MktPosFieldsEq.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem requireIm_debt_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS fc cur : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (room : StackRoom s 320)
    (h : requirePortfolioIm pL fc cur s = .ok () t) :
    StackStep s t 320 ∧ TradeDebtStep pid c mk m pL pS s t := by
  obtain ⟨mem, st⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack pL fc cur room h
  exact ⟨st, TradeDebtStep.of_pres
    (mkt_eq_of_memStackOr_avoid qf.pfL mem (fun _ h => h.elim) ▸ mktDebtFieldsEq_refl _)
    (legs_eq_of_memStackOr_avoid qf.pfL mem (fun _ h => h.elim))
    (legs_eq_of_memStackOr_avoid qf.pfS mem (fun _ h => h.elim)) st.2⟩

private theorem findOrAlloc_existing_mkt {p mktKey : Ptr} {mid idx : UInt64} {s : SvmState}
    (h : findOrAllocLegSlot p mktKey mid s = .ok idx s)
    (hPre : (Leg.read s (legPtrAt p idx)).active ≠ 0) :
    (Leg.read s (legPtrAt p idx)).market = readPubkey s mktKey := by
  unfold findOrAllocLegSlot at h
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, _⟩ := findLegLoop_spec p mid 0 found s scanned scan
  subst scanned
  split at rest
  · obtain ⟨_, s1, hReq, hPure⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨hEq, rfl⟩ := (Leg.require_market_ok_iff ..).mp hReq
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hPure
    exact hEq
  · obtain ⟨empty, scanned, emptyScan, tail⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨_, _, unused⟩ := AbstractKernelInvPfl.findEmptySlotLoop_pure p _ 0 empty _ _ rfl emptyScan
    subst scanned
    svm_step_one tail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    repeat obtain ⟨_, _, _, tail⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨hE, _⟩ := (pure_ok_iff ..).mp tail
    subst hE
    exact (hPre (unused hi)).elim

theorem alloc_debt_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS mktKey : Ptr}
    {mid idx : UInt64} {s t : SvmState} (qf : QuadFrame d m pL pS)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : spansDisjoint mktKey 32 pL PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    (hKeyRd : readPubkey s mktKey = mk)
    (hMkLive : ∃ mA, c.accts mk = some mA ∧ (IsMktAcct pid mA ∨ IsRetiredAcct pid mA))
    (h : findOrAllocLegSlot pL mktKey mid s = .ok idx t) :
    StackStep s t 0 ∧ TradeDebtStep pid c mk m pL pS s t ∧ idx.toNat < 8 ∧
    (Leg.read t (legPtrAt pL idx)).active ≠ 0 ∧ (Leg.read t (legPtrAt pL idx)).market = mk := by
  obtain ⟨hi, hMkt, hAct, hOth, hBranch, hSums⟩ := findOrAllocLegSlot_debt qf.pfL hK hKnw h
  obtain ⟨_, _, _, _, _, mem, hSp, _⟩ := findOrAllocLegSlot_pres qf.pfL mktKey mid h
  have hLS : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    legs_eq_of_memStackOr_avoid qf.pfS (mem.to_memStackOr hHi) fun x hl hs => disj_not_both qf.disjLS hl hs
  have st : StackStep s t 0 := StackStep.of_sp_eq 0 hSp
  rcases hBranch with rfl | ⟨hOldAct, hNewAct, hNewMk, _, hNewSide, hNewRaw⟩
  · exact ⟨st, TradeDebtStep.refl _ _ _ _ _ _ _, hi, hAct, (findOrAlloc_existing_mkt h hAct).trans hKeyRd⟩
  · have hMkT : (Leg.read t (legPtrAt pL idx)).market = mk := hNewMk.trans hKeyRd
    have hSatL : svmPflSat mk (Market.read t m) t pL = svmPflSat mk (Market.read s m) s pL := by
      have hU := svmPflSat_slot_update (mk := mk) (M0 := Market.read s m) (M1 := Market.read t m) hi
        (congrArg Market.kLong hMkt) (congrArg Market.kShort hMkt) hOth
      have hz0 : (if (Leg.read s (legPtrAt pL idx)).active != 0 && (Leg.read s (legPtrAt pL idx)).market == mk then
          refreshSatExcess (Market.read s m) (Leg.read s (legPtrAt pL idx)) else 0) = 0 := by simp [hOldAct]
      have hz1 : (if (Leg.read t (legPtrAt pL idx)).active != 0 && (Leg.read t (legPtrAt pL idx)).market == mk then
          refreshSatExcess (Market.read s m) (Leg.read t (legPtrAt pL idx)) else 0) = 0 := by
        rw [refreshSatExcess_of_flat hNewSide]
        split
        · rfl
        · rfl
      rw [hz0, hz1] at hU
      omega
    have hSatS : svmPflSat mk (Market.read t m) t pS = svmPflSat mk (Market.read s m) s pS := by
      rw [svmPflSat_eq_of_k (congrArg Market.kLong hMkt) (congrArg Market.kShort hMkt)]
      unfold svmPflSat
      exact congrArg List.sum (List.map_congr_left fun j hj => by
        have hj8 : j < 8 := List.mem_range.mp hj
        simp only [hLS (UInt64.ofNat j) (ofNat_lt8' hj8)])
    have hLegsS : svmPflLegs mk t pS = svmPflLegs mk s pS := by
      unfold svmPflLegs
      exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
        have hj8 : j < 8 := List.mem_range.mp hj
        exact hLS (UInt64.ofNat j) (ofNat_lt8' hj8))
    refine ⟨st, ⟨st.2, fun ext u hSt => ⟨congrArg Market.kLong hMkt, congrArg Market.kShort hMkt, by omega, ?_,
      otherMktEq_of_slot_mk hi hOth (Or.inl hOldAct) (Or.inr hMkT), otherMktEq_of_legs hLS⟩⟩, hi, hAct, hMkT⟩
    rw [hSatL, hSatS, Nat.sub_self, Nat.add_zero]
    refine ⟨?_, fun j hj => ?_, fun j hj => hLS j hj ▸ hSt.2.2 j hj⟩
    · rw [hMkt, hLegsS]
      have hS0 := hSums mk (Market.read s m)
      refine mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hSt.1
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) (congrArg (· + _) hS0.1)
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) (congrArg (· + _) hS0.2.1)
      · simp only [unrealLong, sideUnreal_append]
        exact congrArg (· + _) (congrArg (· + _) hS0.2.2.1)
      · simp only [unrealShort, sideUnreal_append]
        exact congrArg (· + _) (congrArg (· + _) hS0.2.2.2)
    · by_cases hji : j = idx
      · subst j
        exact ⟨Or.inr (Or.inr hNewSide), ⟨fun _ => hNewRaw, fun _ => hNewSide⟩, fun _ => hMkT ▸ hMkLive⟩
      · rw [hOth j hj hji]
        exact hSt.2.1 j hj

#print axioms spread_debt_step
#print axioms alloc_debt_step

end Percolator.Verify.AbstractResolveDebtTradeRulesB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeRulesB."
