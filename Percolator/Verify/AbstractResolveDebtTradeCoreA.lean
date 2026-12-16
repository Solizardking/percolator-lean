import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtTradeRulesF

/-!
# `tradeCore` Modes 0 & 1 `TradeDebtStep` Proofs (Issue #158)
-/

namespace Percolator.Verify.AbstractResolveDebtTradeCoreA

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB
open AbstractResolveDebtTradeRulesC AbstractResolveDebtTradeRulesD
open AbstractResolveDebtTradeRulesE AbstractResolveDebtTradeRulesF

/-- Frame and liveness context for the market key pointer passed in `TradeArgs.mktKey`. -/
structure MktKeyCtx (pid : Pubkey) (c : AccountDb) (mk : Pubkey) (d m pL pS mktKey : Ptr) : Prop where
  disjD : spansDisjoint mktKey 32 d Dex.size
  disjM : spansDisjoint mktKey 32 m Market.size
  disjL : spansDisjoint mktKey 32 pL PflOff.size
  disjS : spansDisjoint mktKey 32 pS PflOff.size
  lo : ACC_MEM_LO.toNat ≤ mktKey.toNat
  nw : mktKey.toNat + 32 ≤ 2 ^ 64
  live : ∃ mA, c.accts mk = some mA ∧ (IsMktAcct pid mA ∨ IsRetiredAcct pid mA)

theorem MktKeyCtx.swap {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS mktKey : Ptr}
    (ctx : MktKeyCtx pid c mk d m pL pS mktKey) : MktKeyCtx pid c mk d m pS pL mktKey :=
  ⟨ctx.disjD, ctx.disjM, ctx.disjS, ctx.disjL, ctx.lo, ctx.nw, ctx.live⟩

theorem MktKeyCtx.read_pres {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS mktKey : Ptr}
    {s t : SvmState} (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (mem : MemStackOr s t (QuadWall d m pL pS)) : readPubkey t mktKey = readPubkey s mktKey :=
  readPubkey_eq_of_mem_agree ctx.nw fun x hx =>
    mem x (not_or.mpr ⟨by
      have h1 : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have h2 := ctx.lo
      unfold inSpanNat at hx
      omega,
      fun hw => by
        have hx' : inSpan mktKey 32 x := hx
        rcases hw with hd | hm | hl | hs
        · exact not_inSpan_of_spansDisjoint ctx.disjD hd hx'
        · exact not_inSpan_of_spansDisjoint ctx.disjM hm hx'
        · exact not_inSpan_of_spansDisjoint ctx.disjL hl hx'
        · exact not_inSpan_of_spansDisjoint ctx.disjS hs hx'⟩)

theorem postAdlRawAddU64_pos {qty oi r raw : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (hq : 0 < qty.toNat) (h : postAdlRawAddU64 qty oi r s = .ok raw t) :
    0 < raw.toNat ∧ SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have hHi := room.2
  have hLo := room.1
  have hRule := AbstractPoolBucketTradeRules.postAdl_rule hLo hHi h
  refine ⟨?_, hRule.1, hRule.2⟩
  unfold postAdlRawAddU64 at h
  svm_symexec +split h
  all_goals
    first
      | (subst hret
         exact hq)
      | (subst hret
         split
         · exact hq
         · rename_i hlt
           have hle : ¬ (r_1.toNat < qty.toNat) := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
           omega)

theorem sideCapAndRedU64_bounds {oi rM rL qty red : UInt64} {s t : SvmState} (room : StackRoom s 16)
    (h : sideCapAndRedU64 oi rM rL qty s = .ok red t) :
    0 < red.toNat ∧ red.toNat ≤ rL.toNat ∧ red.toNat ≤ rM.toNat ∧
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  have hHi := room.2
  have hLo := room.1
  have hRule := AbstractPoolBucketTradeRules.sideCap_rule hLo hHi h
  refine ⟨?_, ?_, ?_, hRule.1, hRule.2⟩
  all_goals
    unfold sideCapAndRedU64 at h
    svm_symexec +split h using [proportionalRawRedU64]
    all_goals
      subst hret
      simp only [beq_iff_eq]
      first
        | exact UInt64.lt_iff_toNat_lt.mp hreq_2.1.1
        | exact UInt64.le_iff_toNat_le.mp hreq_2.1.2
        | exact UInt64.le_iff_toNat_le.mp hreq_2.2

/-- Helper: `findOrAllocLegSlot` preserves `readPubkey` on `mktKey`. -/
theorem readPubkey_after_alloc {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS mktKey : Ptr}
    {mid idx : UInt64} {s t : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot pL mktKey mid s = .ok idx t) :
    readPubkey t mktKey = readPubkey s mktKey :=
  ctx.read_pres (((findOrAllocLegSlot_pres qf.pfL mktKey mid h).2.2.2.2.2.1.to_memStackOr hHi).weaken
    fun _ hx => Or.inr (Or.inr (Or.inl hx)))

/-- Helper: `settleAndRefreshLeg` with `allowBankrupt = false` preserves `Market.status` & `Leg.active`. -/
theorem settle_step_side_helper {d m pL pS : Ptr} {idx cur ret : UInt64} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (hi : idx.toNat < 8) (room : StackRoom s 56)
    (hAct : (Leg.read s (legPtrAt pL idx)).active ≠ 0)
    (h : settleAndRefreshLeg d m pL idx cur false s = .ok ret t) :
    (Market.read t m).status = (Market.read s m).status ∧
    (Leg.read t (legPtrAt pL idx)).active ≠ 0 := by
  have hP := settleAndRefreshLeg_pres qf.pfL hi cur hAct room h
  exact ⟨hP.2.1.2.2.1, hP.2.2.2.1.symm ▸ hAct⟩

theorem mktLegsPres_of_spread {d m pL pS : Ptr} {qty px : UInt64} {clamp : Bool} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 16)
    (h : applyExecSpread m pL pS qty px clamp s = .ok () t) :
    StackStep s t 16 ∧ MktLegsPres m pL pS s t := by
  have hHi := room.2
  have vpL := qf.pfL.vp
  have vpS := qf.pfS.vp
  have vhL : SpanValid pL PortfolioHeader.size :=
    ⟨vpL.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) vpL.2⟩
  have vhS : SpanValid pS PortfolioHeader.size :=
    ⟨vpS.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) vpS.2⟩
  have hdrSub : ∀ {p x : Ptr}, SpanValid p PflOff.size → inSpan p PortfolioHeader.size x → inSpan p PflOff.size x :=
    fun vp hx => vp.inSpan_sub (off := 0) (w := PortfolioHeader.size) (by decide)
      (by simpa only [UInt64.add_zero] using hx)
  unfold applyExecSpread PortfolioHeader.add_capital at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, MktLegsPres.refl _ _ _ _⟩)
      | (have fr : SymExec.SymFrame (fun x => inSpan pL PortfolioHeader.size x ∨ inSpan pS PortfolioHeader.size x)
             s t := by svm_frame_close
         have mem := fr.to_memStackOr hHi
         exact ⟨KernelSpecs.stackStep_mono hstack (by omega),
           mkt_eq_of_memStackOr_avoid qf.pfL mem (fun x hx hm => hx.elim
             (fun h1 => not_inSpan_of_spansDisjoint qf.pfL.mp (hdrSub vpL h1) hm)
             (fun h2 => not_inSpan_of_spansDisjoint qf.pfS.mp (hdrSub vpS h2) hm)) ▸ mktDebtFieldsEq_refl _,
           legs_eq_of_memStackOr_hdr qf.pfL mem fun x hx j hj hleg => hx.elim
             (fun h1 => hdr_disj_leg qf.pfL hj h1 hleg)
             (fun h2 => not_inSpan_of_spansDisjoint qf.disjLS (hdrSub vpS h2)
               (legLayout.elemSpan_sub_totalSpan vpL hj ((legLayout_ptr pL j).symm ▸ hleg))),
           legs_eq_of_memStackOr_hdr qf.pfS mem fun x hx j hj hleg => hx.elim
             (fun h1 => not_inSpan_of_spansDisjoint qf.disjLS
               (legLayout.elemSpan_sub_totalSpan vpS hj ((legLayout_ptr pS j).symm ▸ hleg)) (hdrSub vpL h1))
             (fun h2 => hdr_disj_leg qf.pfS hj h2 hleg)⟩)

theorem mktLegsPres_of_fee {d m pL pS : Ptr} {tot : UInt64} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditTradeFee d m tot s = .ok () t) :
    StackStep s t 0 ∧ MktLegsPres m pL pS s t := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have fr : SymExec.SymFrame (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) s t := by svm_frame_close
  have mem := fr.to_memStackOr hHi
  exact ⟨hstack,
    by
      rw [show Market.read t m = _ from by svm_struct_update]
      exact ⟨MktPosFieldsEq.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    legs_eq_of_memStackOr_avoid qf.pfL mem fun x hx hp =>
      hx.elim (fun hd => not_inSpan_of_spansDisjoint qf.pfL.dp hp hd)
        (fun hm => not_inSpan_of_spansDisjoint qf.pfL.mp hp hm),
    legs_eq_of_memStackOr_avoid qf.pfS mem fun x hx hp =>
      hx.elim (fun hd => not_inSpan_of_spansDisjoint qf.pfS.dp hp hd)
        (fun hm => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm)⟩

theorem mktLegsPres_of_premium {d m pL pS : Ptr} {qty px mark oi : UInt64} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : updatePremiumEwma m qty px mark oi s = .ok () t) :
    StackStep s t 0 ∧ MktLegsPres m pL pS s t := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, MktLegsPres.refl _ _ _ _⟩)
      | (have fr : SymExec.SymFrame (inSpan m Market.size) s t := by svm_frame_close
         have mem := fr.to_memStackOr hHi
         exact ⟨hstack,
           by
             rw [show Market.read t m = _ from by svm_struct_update]
             exact ⟨MktPosFieldsEq.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           legs_eq_of_memStackOr_avoid qf.pfL mem fun x hm hp => not_inSpan_of_spansDisjoint qf.pfL.mp hp hm,
           legs_eq_of_memStackOr_avoid qf.pfS mem fun x hm hp => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm⟩)

theorem mktLegsPres_of_setCap {d m pL pS : Ptr} {val : UInt64} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital pL val s = .ok () t) :
    StackStep s t 0 ∧ MktLegsPres m pL pS s t := by
  have vhL : SpanValid pL PortfolioHeader.size :=
    ⟨qf.pfL.vp.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) qf.pfL.vp.2⟩
  svm_symexec h
  have fr : SymExec.SymFrame (inSpan pL PortfolioHeader.size) s t := by svm_frame_close
  have mem := fr.to_memStackOr hHi
  have hdrSub : ∀ {x : Ptr}, inSpan pL PortfolioHeader.size x → inSpan pL PflOff.size x := fun hx =>
    qf.pfL.vp.inSpan_sub (off := 0) (w := PortfolioHeader.size) (by decide) (by simpa only [UInt64.add_zero] using hx)
  exact ⟨hstack,
    mkt_eq_of_memStackOr_avoid qf.pfL mem (fun x hx hm => not_inSpan_of_spansDisjoint qf.pfL.mp (hdrSub hx) hm) ▸
      mktDebtFieldsEq_refl _,
    legs_eq_of_memStackOr_hdr qf.pfL mem fun x hx j hj => hdr_disj_leg qf.pfL hj hx,
    legs_eq_of_memStackOr_avoid qf.pfS mem fun x hx hs => not_inSpan_of_spansDisjoint qf.disjLS hs (hdrSub hx)⟩

theorem mktLegsPres_of_fee_branch {d m pL pS : Ptr} {qty px markP oiRef fee : UInt64}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if fee > 0 then do
      let cL ← PortfolioHeader.get_capital pL
      let cS ← PortfolioHeader.get_capital pS
      SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
      PortfolioHeader.set_capital pL (cL - fee)
      PortfolioHeader.set_capital pS (cS - fee)
      creditTradeFee d m (← checkedAdd64 fee fee)
      updatePremiumEwma m qty px markP oiRef
      else pure ()) s = .ok () t) :
    StackStep s t 0 ∧ MktLegsPres m pL pS s t := by
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_symexec h 3
    obtain ⟨⟨⟩, s1, hCL, h1⟩ := (bind_ok_iff ..).mp h
    obtain ⟨⟨⟩, s2, hCS, h2⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨tot, s3, hAdd, h3⟩ := (bind_ok_iff ..).mp h2
    have hEq3 : s3 = s2 := ((checkedAdd64_ok_iff ..).mp hAdd).2.2.2
    subst hEq3
    obtain ⟨⟨⟩, s4, hFee, hPrem⟩ := (bind_ok_iff ..).mp h3
    obtain ⟨st1, p1⟩ := mktLegsPres_of_setCap qf hHi hCL
    obtain ⟨st2, p2⟩ := mktLegsPres_of_setCap qf.swap (Nat.le_trans st1.2 hHi) hCS
    obtain ⟨st3, p3⟩ := mktLegsPres_of_fee qf (Nat.le_trans st2.2 (Nat.le_trans st1.2 hHi)) hFee
    obtain ⟨st4, p4⟩ := mktLegsPres_of_premium qf
      (Nat.le_trans st3.2 (Nat.le_trans st2.2 (Nat.le_trans st1.2 hHi))) hPrem
    exact ⟨((st1.trans st2).trans st3).trans st4, ((p1.trans p2.swap).trans p3).trans p4⟩
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StackStep.refl _ _, MktLegsPres.refl _ _ _ _⟩

#print axioms postAdlRawAddU64_pos
#print axioms sideCapAndRedU64_bounds

end Percolator.Verify.AbstractResolveDebtTradeCoreA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeCoreA."
