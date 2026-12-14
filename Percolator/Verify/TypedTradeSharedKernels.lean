import Percolator.Verify.TypedTradeOpenCore
import Percolator.Verify.TypedLiqMode1Exists
import LeanSVM.Verify.Hygiene

/-!
Shared stack-preserving (`Below` / `QuadWall`) kernel helpers for constructive compiled
`Core.Kernels.tradeCore` (`mode = 0` open and `mode = 2` Long-to-Long hand-off close):
`mulDiv64Ceil_below`, `computeMarginReq_below`, `applyExecSpread_at_mark`,
`updatePremiumEwma_noFund`, `creditTradeFee_exists`, and `suppliedLiveLeg_slot0`.
-/

namespace Percolator.Verify.TypedTradeSharedKernels

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeOpenCore

/-- `mulDiv64Ceil` preserves all memory at or above `s.stackSp`. -/
theorem mulDiv64Ceil_below {a b denom q : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64Ceil a b denom s = .ok q s') :
    Below s s' (fun _ => False) := by
  have ⟨_, _, hsp, hmem⟩ := Math.mulDiv64Ceil_ok_spec a b denom q s s' hSp h
  refine ⟨fun x hx => ?_, ?_⟩
  · apply hmem x
    right
    exact UInt64.le_iff_toNat_le.mpr (by
      have h1 : ¬ (x.toNat < s.stackSp.toNat) := fun hlt => hx (Or.inl hlt)
      omega)
  · rcases hsp with hsp | hsp
    · rw [hsp]
      exact Nat.le_refl _
    · rw [hsp, u64_sub_toNat_noWrap (by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega)]
      exact Nat.sub_le _ _

/-- Constructive `computeMarginReq` returning exact ceiling fee and `Below s t (fun _ => False)`. -/
theorem computeMarginReq_below {qty markPrice bps : UInt64} {s : SvmState}
    (hPos : 0 < qty.toNat) (room : StackRoom s 16)
    (hNotFit : (qty.toNat * markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hFeeFit : tradeFeeNat qty markPrice bps < 2 ^ 64) :
    ∃ t, computeMarginReq qty markPrice bps s = .ok (UInt64.ofNat (tradeFeeNat qty markPrice bps)) t ∧
      Below s t (fun _ => False) ∧ StackStep s t 16 := by
  have hNz : qty ≠ 0 := fun h => by simp [h] at hPos
  obtain ⟨n1, s1, h1, v1, -, st1, -, -⟩ :=
    mulDiv64Ceil_succeeds_full qty markPrice POS_SCALE s (by decide) hNotFit (room.mono (by omega))
  have hb1 := mulDiv64Ceil_below (Nat.le_trans (by decide) room.1) h1
  have hRoom1 : StackRoom s1 8 := st1.room_after (need := 8) room
  have hFit2 : (n1.toNat * bps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 := by
    rw [v1]
    exact hFeeFit
  obtain ⟨f1, t, h2, v2, -, st2, -, -⟩ :=
    mulDiv64Ceil_succeeds_full n1 bps BPS_DEN s1 (by decide) hFit2 hRoom1
  have hb2 := mulDiv64Ceil_below hRoom1.1 h2
  have hEq : f1 = UInt64.ofNat (tradeFeeNat qty markPrice bps) := by
    apply UInt64.toNat_inj.mp
    rw [v2, v1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFeeFit]
    rfl
  refine ⟨t, ?_, hb1.trans hb2, st1.trans st2⟩
  unfold computeMarginReq
  rw [ite_eq_right (by simp [hNz])]
  exact bind_step h1 (hEq ▸ h2)

/-- `applyExecSpread` is a pure no-op when `execPrice = (Market.read s m).markPrice`. -/
theorem applyExecSpread_at_mark {m pL pS qty : Ptr} {clamp : Bool} {s : SvmState} {M : Market}
    (hM : Market.read s m = M) :
    applyExecSpread m pL pS qty M.markPrice clamp s = .ok () s := by
  unfold applyExecSpread
  by_cases hz : M.markPrice == 0
  · rw [ite_eq_left hz]
    rfl
  · rw [ite_eq_right hz]
    refine bind_step (fieldRun Market.markPrice hM) ?_
    rw [ite_eq_left (beq_self_eq_true M.markPrice)]
    rfl

/-- `updatePremiumEwma` is a pure no-op when `(Market.read s m).fundingCfg = 0`. -/
theorem updatePremiumEwma_noFund {m qty execPrice markP oiRef : Ptr} {s : SvmState} {M : Market}
    (hM : Market.read s m = M) (hNoFund : M.fundingCfg = 0) :
    updatePremiumEwma m qty execPrice markP oiRef s = .ok () s := by
  unfold updatePremiumEwma
  by_cases hz : (execPrice == 0 || markP == 0 || oiRef == 0) = true
  · rw [ite_eq_left hz]
    rfl
  · rw [ite_eq_right hz]
    refine bind_step (fieldRun Market.fundingCfg hM) ?_
    rw [ite_eq_left (beq_iff_eq.mpr hNoFund)]
    rfl

/-- Constructive `creditTradeFee d m totalFee`: debits `D.totalCapital` and credits
`M.rewardAccrued` and `D.totalRewards`, touching only `d ∪ m` with `t.stackSp = s.stackSp`. -/
theorem creditTradeFee_exists {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {totalFee : UInt64} {s : SvmState} {D : Dex} {M : Market}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hTotCap : totalFee.toNat ≤ D.totalCapital.toNat)
    (hRewFit : M.rewardAccrued.toNat + totalFee.toNat < 2 ^ 64)
    (hTotRewFit : D.totalRewards.toNat + totalFee.toNat < 2 ^ 64) :
    ∃ t, creditTradeFee d m totalFee s = .ok () t ∧
      Below s t (QuadWall d m pL pS) ∧ t.stackSp = s.stackSp ∧
      Dex.read t d = { D with totalCapital := D.totalCapital - totalFee,
                              totalRewards := D.totalRewards + totalFee } ∧
      Market.read t m = { M with rewardAccrued := M.rewardAccrued + totalFee } ∧
      PortfolioHeader.read t pL = PortfolioHeader.read s pL ∧
      PortfolioHeader.read t pS = PortfolioHeader.read s pS ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
  have pf := qf.pfL
  have hNw {b w off : UInt64} (vb : SpanValid b w) (hf : off.toNat + 8 ≤ w.toNat) :
      (b + off).toNat + 8 ≤ 2 ^ 64 := by
    have h2 := vb.2
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  obtain ⟨_, s1, h1⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalCapitalOff) (delta := totalFee) (s := s) (by
      rw [show s.readU64 (d + Dex.totalCapitalOff) = (Dex.read s d).totalCapital from rfl, hD]
      exact hTotCap)
  obtain ⟨rd1, -, -, -, w1⟩ := Dex.read_after_sub_totalCapital d totalFee _ _ _ _ pf.vd h1
  have hEq1 := ((subU64At_ok_iff ..).mp h1).2.2.2
  have sp1 : s1.stackSp = s.stackSp := hEq1 ▸ rfl
  have hb1 : Below s s1 (QuadWall d m pL pS) := by
    refine ⟨fun x hx => ?_, Nat.le_of_eq (congrArg UInt64.toNat sp1)⟩
    have hNe : ¬ inSpan (d + Dex.totalCapitalOff) 8 x := fun hi =>
      hx (Or.inr (Or.inl (pf.vd.inSpan_sub (by decide) hi)))
    rw [hEq1]
    exact mem_writeU64_outside_span s (d + Dex.totalCapitalOff) x _ (hNw pf.vd (by decide)) hNe
  have hM1 : Market.read s1 m = M :=
    (Market.read_eq_of_memStackOr pf.vm (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact pf.vd.inSpan_sub (by decide) hx) w1) fun _ hm hd =>
      not_inSpan_of_spansDisjoint pf.dm hm hd).trans hM
  obtain ⟨_, s2, h2⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.rewardAccruedOff) (delta := totalFee) (s := s1) (by
      rw [show s1.readU64 (m + Market.rewardAccruedOff) = (Market.read s1 m).rewardAccrued from rfl, hM1]
      exact hRewFit)
  obtain ⟨rm2, -, -, -, w2⟩ := Market.read_after_add_rewardAccrued _ _ _ _ _ pf.vm h2
  have hEq2 := ((addU64AtErr_ok_iff ..).mp h2).2.2.2
  have sp2 : s2.stackSp = s1.stackSp := hEq2 ▸ rfl
  have hb2 : Below s1 s2 (QuadWall d m pL pS) := by
    refine ⟨fun x hx => ?_, Nat.le_of_eq (congrArg UInt64.toNat sp2)⟩
    have hNe : ¬ inSpan (m + Market.rewardAccruedOff) 8 x := fun hi =>
      hx (Or.inr (Or.inr (Or.inl (pf.vm.inSpan_sub (by decide) hi))))
    rw [hEq2]
    exact mem_writeU64_outside_span s1 (m + Market.rewardAccruedOff) x _ (hNw pf.vm (by decide)) hNe
  have hD2 : Dex.read s2 d = { D with totalCapital := D.totalCapital - totalFee } := by
    have hEq := Dex.read_eq_of_memStackOr pf.vd (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact pf.vm.inSpan_sub (by decide) hx) w2) fun _ hd hm =>
      not_inSpan_of_spansDisjoint pf.dm hm hd
    rw [hEq, rd1, hD]
  obtain ⟨_, t, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalRewardsOff) (delta := totalFee) (s := s2) (by
      rw [show s2.readU64 (d + Dex.totalRewardsOff) = (Dex.read s2 d).totalRewards from rfl, hD2]
      exact hTotRewFit)
  obtain ⟨rd3, -, -, -, w3⟩ := Dex.read_after_add_totalRewards _ _ _ _ _ pf.vd h3
  have hEq3 := ((addU64AtErr_ok_iff ..).mp h3).2.2.2
  have sp3 : t.stackSp = s2.stackSp := hEq3 ▸ rfl
  have hb3 : Below s2 t (QuadWall d m pL pS) := by
    refine ⟨fun x hx => ?_, Nat.le_of_eq (congrArg UInt64.toNat sp3)⟩
    have hNe : ¬ inSpan (d + Dex.totalRewardsOff) 8 x := fun hi =>
      hx (Or.inr (Or.inl (pf.vd.inSpan_sub (by decide) hi)))
    rw [hEq3]
    exact mem_writeU64_outside_span s2 (d + Dex.totalRewardsOff) x _ (hNw pf.vd (by decide)) hNe
  have hMt : Market.read t m = { M with rewardAccrued := M.rewardAccrued + totalFee } := by
    have hEq := Market.read_eq_of_memStackOr pf.vm (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact pf.vd.inSpan_sub (by decide) hx) w3) fun _ hm hd =>
      not_inSpan_of_spansDisjoint pf.dm hm hd
    rw [hEq, rm2, hM1]
  have hWdm : MemStackOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
    ((MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
        cases List.mem_singleton.mp hg
        exact Or.inl (pf.vd.inSpan_sub (by decide) hx)) w1).trans_same
      (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
        cases List.mem_singleton.mp hg
        exact Or.inr (pf.vm.inSpan_sub (by decide) hx)) w2)).trans_same
      (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
        cases List.mem_singleton.mp hg
        exact Or.inl (pf.vd.inSpan_sub (by decide) hx)) w3)
  have hPflPres {p : Ptr} (pfp : PFrame d m p) :
      PortfolioHeader.read t p = PortfolioHeader.read s p ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    ⟨PortfolioHeader.read_eq_of_memStackOr (pfp.vp.mono (by decide)) hWdm fun _ hp hor =>
        hor.elim (not_inSpan_of_spansDisjoint pfp.dp (hdr_pfl hp))
          (not_inSpan_of_spansDisjoint pfp.mp (hdr_pfl hp)),
      fun j hj => Leg.read_eq_of_memStackOr (pfp.leg hj).vl hWdm fun _ hl hor =>
        hor.elim (not_inSpan_of_spansDisjoint pfp.dp (legPtrAt_inSpan_pfl pfp hj hl))
          (not_inSpan_of_spansDisjoint pfp.mp (legPtrAt_inSpan_pfl pfp hj hl))⟩
  refine ⟨t, bind_step h1 (bind_step h2 (bind_step h3 rfl)),
    (hb1.trans hb2).trans hb3, sp3.trans (sp2.trans sp1), ?_, hMt,
    (hPflPres qf.pfL).1, (hPflPres qf.pfS).1, (hPflPres qf.pfL).2, (hPflPres qf.pfS).2⟩
  rw [rd3, hD2]

/-- Builds `SuppliedLiveLeg p (legPtrAt p 0) freshCtx curSlot u` from `Below sArgs u (QuadWall d m pL pS)`
when `mktSlot` is the sole entry in `mktArr` (`freshCtx + 8`), its key matches slot 0's `leg.market`,
and `mktSlot`'s header (`key`, `owner`, `dataLen`) and `progIdPtr` lie outside `QuadWall`. -/
theorem suppliedLiveLeg_slot0 {d m pL pS p mktSlot progIdPtr curSlot : Ptr}
    (qf : QuadFrame d m pL pS) {sArgs u : SvmState}
    (hP : p = pL ∨ p = pS)
    (hSpArgs : sArgs.stackSp = STACK_MEM_HI - 88)
    (hBelow : Below sArgs u (QuadWall d m pL pS))
    (hMktNz : mktSlot ≠ 0) (hDataPtr : AccountView.dataPtr mktSlot = m)
    (hMktArr : sArgs.readU64 (STACK_MEM_HI - 8) = mktSlot)
    (hFc0 : sArgs.readU64 (STACK_MEM_HI - 48 + 0) = progIdPtr)
    (hFc8 : sArgs.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8)
    (hFc16 : sArgs.readU64 (STACK_MEM_HI - 48 + 16) = 1)
    (hMktKey : readPubkey u (AccountView.keyPtr mktSlot) = (Leg.read u (legPtrAt p 0)).market)
    (hMktOwn : readPubkey u (AccountView.ownerPtr mktSlot) = readPubkey u progIdPtr)
    (hMktSz : u.readU64 (mktSlot + ABI.accDataLenOffset) = Market.size)
    (hMagic : (Market.read u m).magic = MAGIC_MARKET)
    (hSide : (Leg.read u (legPtrAt p 0)).side ≠ SIDE_FLAT)
    (hPos : 0 < (Leg.read u (legPtrAt p 0)).rawBasis.toNat)
    (hBk : (Leg.read u (legPtrAt p 0)).bankruptMark = 0)
    (hEntry : (Leg.read u (legPtrAt p 0)).entryK = kSideOf (Leg.read u (legPtrAt p 0)) (Market.read u m))
    (hFresh : let M := Market.read u m
      (if curSlot ≥ M.lastOracleSlot then curSlot - M.lastOracleSlot else 0) ≤ M.maxStaleness)
    (hPost : ((Market.read u m).lastOracleSlot != curSlot ||
      (Leg.read u (legPtrAt p 0)).postOracle == 1) = true)
    (hMm : (Leg.read u (legPtrAt p 0)).cachedMm.toNat =
      newMarginNat (Leg.read u (legPtrAt p 0)) (Market.read u m) (Market.read u m).mmBps)
    (hFits : SyncFits (Leg.read u (legPtrAt p 0)) (Market.read u m) (PortfolioHeader.read u p)) :
    ∃ hSup : SuppliedLiveLeg p (legPtrAt p 0) (STACK_MEM_HI - 48) curSlot u,
      hSup.market = mktSlot := by
  have hCell (c : Ptr) (hLo : (STACK_MEM_HI - 88 : UInt64).toNat ≤ c.toNat)
      (hHi : c.toNat + 8 ≤ STACK_MEM_HI.toNat) : u.readU64 c = sArgs.readU64 c :=
    cell_eq hBelow (hSpArgs ▸ hLo) hHi fun _ hx => stack_not_wall qf hx
  have rMkt : u.readU64 (STACK_MEM_HI - 8) = mktSlot := (hCell _ (by decide) (by decide)).trans hMktArr
  have rFc0 : u.readU64 (STACK_MEM_HI - 48) = progIdPtr := by
    have := (hCell (STACK_MEM_HI - 48) (by decide) (by decide)).trans (by simpa [u64_add_0] using hFc0)
    exact this
  have rFc8 : u.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8 :=
    (hCell _ (by decide) (by decide)).trans hFc8
  have rFc16 : u.readU64 (STACK_MEM_HI - 48 + 16) = 1 :=
    (hCell _ (by decide) (by decide)).trans hFc16
  have hLegSpan : SpanValid (legPtrAt p 0) Leg.size := by
    rcases hP with rfl | rfl
    · exact (qf.pfL.leg (by decide : (0 : UInt64).toNat < 8)).vl
    · exact (qf.pfS.leg (by decide : (0 : UInt64).toNat < 8)).vl
  have hArr : (if u.readU64 (STACK_MEM_HI - 48 + 16) > 0 then
      findMktInArrLoop (u.readU64 (STACK_MEM_HI - 48 + 8)) (legPtrAt p 0 + Leg.marketOff) 0
        (u.readU64 (STACK_MEM_HI - 48 + 16))
      else pure 0) u = .ok mktSlot u := by
    rw [rFc16, rFc8, ite_eq_left (by decide : (1 : UInt64) > 0)]
    unfold findMktInArrLoop
    rw [dite_eq_left (by decide : (0 : UInt64) < 1)]
    have hLoad : loadU64 (STACK_MEM_HI - 8) ((0 : UInt64) * 8) u = .ok mktSlot u := by
      rw [loadU64_ok_iff]
      refine ⟨?_, rfl⟩
      simpa using rMkt.symm
    refine bind_step hLoad ?_
    have hEq : pubkeyEq (AccountView.keyPtr mktSlot) (legPtrAt p 0 + Leg.marketOff) u = .ok true u :=
      (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hMktKey).symm, rfl⟩
    refine bind_step hEq ?_
    rfl
  exact ⟨⟨mktSlot, mktSlot, hArr, Or.inl ⟨hMktNz, rfl⟩, hMktNz,
    ⟨hLegSpan, rFc0 ▸ hMktOwn, hMktSz, hDataPtr ▸ hMagic, hSide, hPos, hBk,
      hDataPtr ▸ hEntry, hDataPtr ▸ hFresh, hDataPtr ▸ hPost, hDataPtr ▸ hMm, hDataPtr ▸ hFits⟩⟩, rfl⟩

/-- Any successful `requirePortfolioIm` under `StackRoom s 320` preserves all memory at or
above `s.stackSp` (`Below s t (fun _ => False)`) and consumes at most 320 stack bytes. -/
theorem requirePortfolioIm_below {d m p fc cur : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (hSp : StackRoom s 320) (h : requirePortfolioIm p fc cur s = .ok () t) :
    Below s t (fun _ => False) ∧ StackStep s t 320 := by
  unfold requirePortfolioIm at h
  obtain ⟨_, u, hLoop, r1⟩ := (bind_ok_iff ..).mp h
  have hB := (checkAllLegsFreshLoop_stepB pf fc cur 0 true (by simpa using hSp) hLoop).1
  obtain ⟨_, _, hc, r2⟩ := (bind_ok_iff ..).mp r1
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hc
  obtain ⟨_, _, hl, r3⟩ := (bind_ok_iff ..).mp r2
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hl
  obtain ⟨_, _, ha, r4⟩ := (bind_ok_iff ..).mp r3
  obtain ⟨-, -, -, rfl⟩ := (checkedAdd64_ok_iff ..).mp ha
  obtain ⟨_, _, hi, r5⟩ := (bind_ok_iff ..).mp r4
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hi
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp r5
  exact ⟨⟨hB.2.1, hB.1.2⟩, hB.1⟩

#print axioms mulDiv64Ceil_below
#print axioms computeMarginReq_below
#print axioms applyExecSpread_at_mark
#print axioms updatePremiumEwma_noFund
#print axioms creditTradeFee_exists
#print axioms suppliedLiveLeg_slot0
#print axioms requirePortfolioIm_below

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeSharedKernels."

end Percolator.Verify.TypedTradeSharedKernels
