import Percolator.Verify.TypedTradeOpenCore
import Percolator.Verify.AbstractLiqMode1ExistsB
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
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.AbstractLiqMode1ExistsB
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
  obtain ⟨vd, vm, vpL, dm, dpL, mpL⟩ := qf.pfL
  obtain ⟨-, -, vpS, -, dpS, mpS⟩ := qf.pfS
  obtain ⟨_, s1, h1⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalCapitalOff) (delta := totalFee) (s := s) (by
      rw [show s.readU64 (d + Dex.totalCapitalOff) = (Dex.read s d).totalCapital from rfl, hD]
      exact hTotCap)
  obtain ⟨rd1, -, -, -, _⟩ := Dex.read_after_sub_totalCapital d totalFee _ _ _ _ vd h1
  have hM1 : Market.read s1 m = M := by
    have h1' := h1
    svm_symexec h1'
    rw [← hM]
    svm_struct_update
  obtain ⟨_, s2, h2⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.rewardAccruedOff) (delta := totalFee) (s := s1) (by
      rw [show s1.readU64 (m + Market.rewardAccruedOff) = (Market.read s1 m).rewardAccrued from rfl, hM1]
      exact hRewFit)
  obtain ⟨rm2, -, -, -, _⟩ := Market.read_after_add_rewardAccrued _ _ _ _ _ vm h2
  have hD2 : Dex.read s2 d = { D with totalCapital := D.totalCapital - totalFee } := by
    have h2' := h2
    svm_symexec h2'
    have hEq : Dex.read s2 d = Dex.read s1 d := by svm_struct_update
    rw [hEq, rd1, hD]
  obtain ⟨_, t, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalRewardsOff) (delta := totalFee) (s := s2) (by
      rw [show s2.readU64 (d + Dex.totalRewardsOff) = (Dex.read s2 d).totalRewards from rfl, hD2]
      exact hTotRewFit)
  obtain ⟨rd3, -, -, -, _⟩ := Dex.read_after_add_totalRewards _ _ _ _ _ vd h3
  have hMt : Market.read t m = { M with rewardAccrued := M.rewardAccrued + totalFee } := by
    have h3' := h3
    svm_symexec h3'
    have hEq : Market.read t m = Market.read s2 m := by svm_struct_update
    rw [hEq, rm2, hM1]
  have hRun : creditTradeFee d m totalFee s = .ok () t := bind_step h1 (bind_step h2 (bind_step h3 rfl))
  have hSym := hRun
  unfold creditTradeFee at hSym
  svm_symexec hSym 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hSym
  svm_step_compose => writes
  have hQuad : Below s t (QuadWall d m pL pS) :=
    ⟨writes.mem.weaken (by
      change ∀ x, _ → QuadWall d m pL pS x
      unfold QuadWall
      svm_wall_sub), writes.stack.2⟩
  refine ⟨t, hRun, hQuad, UInt64.toNat_inj.mp (Nat.le_antisymm writes.stack.2 writes.stack.1),
    rd3.trans (congrArg (fun x => { x with totalRewards := x.totalRewards + totalFee }) hD2),
    hMt, ?_, ?_, ?_, ?_⟩
  · svm_struct_update
  · svm_struct_update
  · intro j hj
    have vl := (qf.pfL.leg hj).vl
    have := legPtrAt_toNat qf.pfL hj
    svm_struct_update
  · intro j hj
    have vl := (qf.pfS.leg hj).vl
    have := legPtrAt_toNat qf.pfS hj
    svm_struct_update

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
    Below s t (fun _ => False) ∧ StackStep s t 320 :=
  have hB := (checkAllLegsFreshLoop_stepB pf fc cur 0 true (by simpa using hSp)
    (TypedTradeAndLiqSpecs.requirePortfolioIm_header h).1).1
  ⟨⟨hB.2.1, hB.1.2⟩, hB.1⟩

#print axioms mulDiv64Ceil_below
#print axioms computeMarginReq_below
#print axioms applyExecSpread_at_mark
#print axioms updatePremiumEwma_noFund
#print axioms creditTradeFee_exists
#print axioms suppliedLiveLeg_slot0
#print axioms requirePortfolioIm_below

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeSharedKernels."

end Percolator.Verify.TypedTradeSharedKernels
