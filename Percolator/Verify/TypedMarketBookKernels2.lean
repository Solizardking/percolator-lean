import Percolator.Verify.TypedMarketBookKernels2Aux

/-!
# Shared Kernel Specs Part 2: `settleAndRefreshLeg_book` (Issue #146)

Proves `settleAndRefreshLeg_book`: full `SettleBookRel` preservation across all branches of
`settleAndRefreshLeg` (gain, firewall loss, wind-down trigger, winner realization, margin sync).
-/

namespace Percolator.Verify.TypedMarketBookKernels2

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 TypedMarketSumsTransport TypedMarketSumsT1
open TypedPoolBucketBase TypedPoolBucketKernels TypedMarketBookBase TypedMarketBookTransport
open TypedMarketBookKernels1 TypedWindDownDrainPnlMath
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical

open TypedMarketBookKernels2Aux

private theorem tailToSettle {d m p i : Ptr} {s t : SvmState}
    (r : TailBookRel d m p i (Leg.read s (legPtrAt p i)).posPnl s t) : SettleBookRel d m p i s t :=
  ⟨r.res, r.nextId, r.mid, r.rawL, r.rawS, r.actL, fun hne => r.st ▸ hne, r.pnl,
    r.legAct, r.legSide, r.legRaw, r.legMkt, r.legMid, r.flatLock, r.otherLeg⟩

private theorem loss_book {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot k pp loss rr : UInt64) (ab : Bool) (room : StackRoom s 48)
    (hPp : pp = (Leg.read s (legPtrAt p i)).posPnl)
    (h : (settleFirewallLoss d m p (legPtrAt p i) pp loss ab >>= lossTail d m p i slot k) s = .ok rr t) :
    SettleBookRel d m p i s t := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  bdn ret u hl
  have hb := sfl_book f hl
  obtain ⟨_, _, _, _, _, _, _, _, cl, _, _, _, _, _, _, _, _, _, _⟩ :=
    settleFirewallLoss_spec f pp loss ab s u ret c.rd c.rm c.rh c.rl hl
  have c := c.trans cl
  have sr : StackRoom u 48 := StackRoom.of_sp_eq room
    ((TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab).1 _ _ _ _ _ hl)
  have finishLoss {u' : SvmState}
      (hRd : Dex.read u' d = Dex.read u d)
      (hRmB : (Market.read u' m).marketId = (Market.read u m).marketId ∧
        (Market.read u' m).rawBasisLong = (Market.read u m).rawBasisLong ∧
        (Market.read u' m).rawBasisShort = (Market.read u m).rawBasisShort ∧
        (Market.read u' m).activeLegs = (Market.read u m).activeLegs ∧
        (Market.read u' m).totalPosPnl = (Market.read u m).totalPosPnl ∧
        (Market.read u' m).realizedPool = (Market.read u m).realizedPool)
      (hSt : (Market.read s m).status ≠ STATUS_RESOLVED → (Market.read u' m).status ≠ STATUS_RESOLVED)
      (hL : Leg.read u' (legPtrAt p i) = Leg.read u (legPtrAt p i))
      (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read u' (legPtrAt p j) = Leg.read s (legPtrAt p j))
      (nxt : TailBookRel d m p i ret.1 u' t) : SettleBookRel d m p i s t := by
    have hPnl1 := hb.2.2.2.2.2.2.2.1
    rw [hPp] at hPnl1
    have hPnl2 := nxt.pnl
    rw [hRmB.2.2.2.2.1] at hPnl2
    have hResU : ResidualDelta u u' d m := by
      unfold ResidualDelta
      rw [hRd, hRmB.2.2.2.2.2]
    exact ⟨hb.1.trans (hResU.trans nxt.res),
      nxt.nextId.trans ((congrArg Dex.nextMarketId hRd).trans hb.2.1),
      nxt.mid.trans (hRmB.1.trans hb.2.2.1),
      nxt.rawL.trans (hRmB.2.1.trans hb.2.2.2.1),
      nxt.rawS.trans (hRmB.2.2.1.trans hb.2.2.2.2.1),
      nxt.actL.trans (hRmB.2.2.2.1.trans hb.2.2.2.2.2.1),
      fun hne => nxt.st ▸ hSt hne, by omega,
      nxt.legAct.trans ((congrArg Leg.active hL).trans hb.2.2.2.2.2.2.2.2.1),
      nxt.legSide.trans ((congrArg Leg.side hL).trans hb.2.2.2.2.2.2.2.2.2.1),
      nxt.legRaw.trans ((congrArg Leg.rawBasis hL).trans hb.2.2.2.2.2.2.2.2.2.2.1),
      nxt.legMkt.trans ((congrArg Leg.market hL).trans hb.2.2.2.2.2.2.2.2.2.2.2.1),
      nxt.legMid.trans ((congrArg Leg.marketId hL).trans hb.2.2.2.2.2.2.2.2.2.2.2.2),
      fun hfl => nxt.flatLock (hfl.elim
        (fun hs => Or.inl ((congrArg Leg.side hL).trans (hb.2.2.2.2.2.2.2.2.2.1.trans hs)))
        (fun hr => Or.inr ((congrArg Leg.rawBasis hL).trans (hb.2.2.2.2.2.2.2.2.2.2.1.trans hr)))),
      fun j hj hne => (nxt.otherLeg j hj hne).trans (hOth j hj hne)⟩
  unfold lossTail at h
  repeat' (first | ctx_peel_step h | unlet_run h | svm_peel_step h | split at h)
  all_goals
    have nxt := finK_book pf hi slot k ret.1 ret.2 rr h (by
      first | exact sr | exact StackRoom.of_sp_eq sr (storeU8_sp hk))
    first
    | exact finishLoss rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun hne => hb.2.2.2.2.2.2.1 ▸ hne)
        rfl (fun j hj hne => Ctx.other_leg pf hi hj hne.symm c) nxt
    | exact finishLoss (by rw [c.rd, cl.rd])
        ⟨by rw [c.rm, cl.rm], by rw [c.rm, cl.rm], by rw [c.rm, cl.rm],
          by rw [c.rm, cl.rm], by rw [c.rm, cl.rm], by rw [c.rm, cl.rm]⟩
        (fun _ hEq => by
          rw [c.rm] at hEq
          dsimp only at hEq
          exact absurd hEq (by decide))
        (by rw [c.rl, cl.rl]) (fun j hj hne => Ctx.other_leg pf hi hj hne.symm c) nxt

/-- `settleAndRefreshLeg` satisfies the full `SettleBookRel` contract on `PFrame d m p`. -/
theorem settleAndRefreshLeg_book {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} {slot rr : UInt64} {ab : Bool} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i slot ab s = .ok rr t) : SettleBookRel d m p i s t := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold settleAndRefreshLeg at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize kEq : s.readU64 (m + if (Leg.read s (legPtrAt p i)).side == SIDE_LONG then
      Market.kLongOff else Market.kShortOff) = k at h
    split at h
    · bdn gain mid hm
      have step := (mulDiv64Sat_spec (by decide) (room.mono (by decide)) hm).2
      have c := c.stackOnly f step.2.1
      bdn pn u hg
      obtain ⟨hpn, spEq, _, cg⟩ := creditSatGain_spec f _ gain pn mid u c.rd c.rm c.rh c.rl hg
      have c := c.trans cg
      have nxt := finK_book pf hi slot k pn 0 rr h (StackRoom.of_sp_eq (StackStep.room_after room step.1) spEq)
      have nw := satAddGain_noWrap_both gain (Leg.read s (legPtrAt p i)).posPnl (Market.read s m).totalPosPnl
      have hPnlU : (Market.read u m).totalPosPnl.toNat + (Leg.read s (legPtrAt p i)).posPnl.toNat =
          (Market.read s m).totalPosPnl.toNat + pn.toNat := by
        rw [c.rm, hpn]
        dsimp only
        rw [u64_add_toNat nw.1, u64_add_toNat nw.2]
        omega
      have hPnlF := nxt.pnl
      have hResU : ResidualDelta s u d m := by
        unfold ResidualDelta
        rw [c.rd, c.rm]
      exact ⟨hResU.trans nxt.res, nxt.nextId.trans (by rw [c.rd]), nxt.mid.trans (by rw [c.rm]),
        nxt.rawL.trans (by rw [c.rm]), nxt.rawS.trans (by rw [c.rm]), nxt.actL.trans (by rw [c.rm]),
        fun hne => by
          rw [nxt.st, c.rm]
          exact hne,
        by omega, nxt.legAct.trans (by rw [c.rl]), nxt.legSide.trans (by rw [c.rl]),
        nxt.legRaw.trans (by rw [c.rl]), nxt.legMkt.trans (by rw [c.rl]), nxt.legMid.trans (by rw [c.rl]),
        fun hfl => nxt.flatLock (by
          rw [c.rl]
          exact hfl),
        fun j hj hne => (nxt.otherLeg j hj hne).trans (Ctx.other_leg pf hi hj hne.symm c)⟩
    · split at h
      · bdn loss mid hm
        have step := (mulDiv64CeilSat_spec (by decide) (room.mono (by decide)) hm).2
        have hD := Dex.read_eq_of_memStackOr pf.vd step.2.1 (fun _ _ => id)
        have hM := Market.read_eq_of_memStackOr pf.vm step.2.1 (fun _ _ => id)
        have hL (j : UInt64) (hj : j.toNat < 8) := Leg.read_eq_of_memStackOr (pf.leg hj).vl step.2.1 (fun _ _ => id)
        have lb := loss_book pf hi slot k _ loss rr ab (StackStep.room_after room step.1) (by rw [hL i hi]) h
        exact ⟨(ResidualDelta.of_reads hD hM).trans lb.res, lb.nextId.trans (congrArg Dex.nextMarketId hD),
          lb.mid.trans (congrArg Market.marketId hM), lb.rawL.trans (congrArg Market.rawBasisLong hM),
          lb.rawS.trans (congrArg Market.rawBasisShort hM), lb.actL.trans (congrArg Market.activeLegs hM),
          fun hne => lb.notRes (hM ▸ hne), by
            have hp := lb.pnl
            rwa [hM, hL i hi] at hp,
          lb.legAct.trans (congrArg Leg.active (hL i hi)), lb.legSide.trans (congrArg Leg.side (hL i hi)),
          lb.legRaw.trans (congrArg Leg.rawBasis (hL i hi)), lb.legMkt.trans (congrArg Leg.market (hL i hi)),
          lb.legMid.trans (congrArg Leg.marketId (hL i hi)),
          fun hfl => lb.flatLock (by rwa [hL i hi]),
          fun j hj hne => (lb.otherLeg j hj hne).trans (hL j hj)⟩
      · exact tailToSettle (finK_book pf hi slot k _ 0 rr h (room.mono (by decide)))
  · exact tailToSettle (tailK_book pf hi slot _ 0 rr h (room.mono (by decide)))

#print axioms settleAndRefreshLeg_book

end Percolator.Verify.TypedMarketBookKernels2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookKernels2."
