import Percolator.Verify.TypedTradeOpenStep
import LeanSVM.Verify.Hygiene

/-!
Reusable phase helpers for constructive `Core.Kernels.tradeCore`:
`QuadFrame` framing lemmas, balanced pure helpers (`postAdlRawAddU64_empty`, `deriveAdlU64_bal`,
`legCloseCap_bal`), `open_mode0_alloc_settle`, and single-leg `run_im_bal_slot0`.
-/

namespace Percolator.Verify.TypedTradeOpenPhases

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.AbstractLiqMode1ExistsB
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeChainKernels
open Percolator.Verify.TypedTradeChainPrefix Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedTradeSharedKernels Percolator.Verify.TypedTradeOpenStep

/-- Swaps `pL` and `pS` inside a `QuadFrame`. -/
theorem quadSymm {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) : QuadFrame d m pS pL :=
  ⟨qf.pfS, qf.pfL, spansDisjoint_symm qf.disjLS⟩
/-- Weakens `MemBelowSpOr s t (TriWall d m pL)` to `Below s t (QuadWall d m pL pS)`. -/
theorem below_triL {d m pL pS : Ptr} {s t : SvmState}
    (hm : MemBelowSpOr s t (TriWall d m pL)) (hd : t.stackSp.toNat ≤ s.stackSp.toNat) :
    Below s t (QuadWall d m pL pS) :=
  ⟨hm.weaken (Nat.le_refl _) fun _ h => by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h)), hd⟩
/-- Weakens `MemBelowSpOr s t (TriWall d m pS)` to `Below s t (QuadWall d m pL pS)`. -/
theorem below_triS {d m pL pS : Ptr} {s t : SvmState}
    (hm : MemBelowSpOr s t (TriWall d m pS)) (hd : t.stackSp.toNat ≤ s.stackSp.toNat) :
    Below s t (QuadWall d m pL pS) :=
  ⟨hm.weaken (Nat.le_refl _) fun _ h => by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h)), hd⟩
/-- Weakens `MemBelowSpOr s t (MktPflWall m pL)` to `Below s t (QuadWall d m pL pS)`. -/
theorem below_mpL {d m pL pS : Ptr} {s t : SvmState}
    (hm : MemBelowSpOr s t (MktPflWall m pL)) (hd : t.stackSp.toNat ≤ s.stackSp.toNat) :
    Below s t (QuadWall d m pL pS) :=
  ⟨hm.weaken (Nat.le_refl _) fun _ h => by
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h)), hd⟩
/-- Weakens `MemBelowSpOr s t (MktPflWall m pS)` to `Below s t (QuadWall d m pL pS)`. -/
theorem below_mpS {d m pL pS : Ptr} {s t : SvmState}
    (hm : MemBelowSpOr s t (MktPflWall m pS)) (hd : t.stackSp.toNat ≤ s.stackSp.toNat) :
    Below s t (QuadWall d m pL pS) :=
  ⟨hm.weaken (Nat.le_refl _) fun _ h => by
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h)), hd⟩
/-- `postAdlRawAddU64` on an empty side returns `qty` purely. -/
theorem postAdlRawAddU64_empty (qty : UInt64) (s : SvmState) :
    postAdlRawAddU64 qty 0 0 s = .ok qty s := by
  unfold postAdlRawAddU64
  rw [ite_eq_left (by decide : ((0 : UInt64) == 0) = true)]
  rfl
/-- `deriveAdlU64` on a balanced side (`oi = raw`) returns `ADL_ONE` purely. -/
theorem deriveAdlU64_bal (qty : UInt64) (s : SvmState) :
    deriveAdlU64 qty qty s = .ok ADL_ONE s := by
  unfold deriveAdlU64
  rw [ite_eq_left (by simp)]
  rfl
/-- `legCloseCap` on a balanced positive side (`raw = oi = rawB > 0`) returns `qty` purely. -/
theorem legCloseCap_bal {qty : UInt64} (hPos : 0 < qty.toNat) (s : SvmState) :
    legCloseCap qty qty qty s = .ok qty s := by
  have hNe : (qty == 0) = false := beq_false_of_ne fun h => by
    rw [h, UInt64.toNat_zero] at hPos
    exact Nat.lt_irrefl 0 hPos
  unfold legCloseCap
  rw [ite_eq_right (by simp [hNe]), ite_eq_left (by simp)]
  rfl

/-- Runs `requirePortfolioIm p (STACK_MEM_HI - 48) curSlot` on a single-leg portfolio whose
slot 0 holds an `openedLeg` on a balanced side (`oi = raw = qty`) with slots 1..7 empty. -/
theorem run_im_bal_slot0 {d m pL pS p mktSlot progIdPtr : Ptr} (qf : QuadFrame d m pL pS)
    {side : UInt8} {qty curSlot mm im : UInt64} {sArgs u : SvmState}
    {M : Market} {H : PortfolioHeader} {mktKey : Pubkey}
    (hP : p = pL ∨ p = pS) (hSide : side ≠ SIDE_FLAT) (hPos : 0 < qty.toNat)
    (hSpArgs : sArgs.stackSp = STACK_MEM_HI - 88)
    (hBelow : Below sArgs u (QuadWall d m pL pS))
    (hMktNz : mktSlot ≠ 0) (hDataPtr : AccountView.dataPtr mktSlot = m)
    (hMktArr : sArgs.readU64 (STACK_MEM_HI - 8) = mktSlot)
    (hFc0 : sArgs.readU64 (STACK_MEM_HI - 48 + 0) = progIdPtr)
    (hFc8 : sArgs.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8)
    (hFc16 : sArgs.readU64 (STACK_MEM_HI - 48 + 16) = 1)
    (hMktKey : readPubkey u (AccountView.keyPtr mktSlot) = mktKey)
    (hMktOwn : readPubkey u (AccountView.ownerPtr mktSlot) = readPubkey u progIdPtr)
    (hMktSz : u.readU64 (mktSlot + ABI.accDataLenOffset) = Market.size)
    (hM : Market.read u m = M) (hH : PortfolioHeader.read u p = H)
    (hL0 : Leg.read u (legPtrAt p 0) = openedLeg M mktKey side qty mm im curSlot)
    (hLo : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read u (legPtrAt p j) = zeroLeg)
    (hMagic : M.magic = MAGIC_MARKET)
    (hFresh : (if curSlot ≥ M.lastOracleSlot then curSlot - M.lastOracleSlot else 0) ≤ M.maxStaleness)
    (hBal : (if side = SIDE_LONG then M.oiLong else M.oiShort) = qty ∧
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = qty)
    (hNotFit : (qty.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmEq : mm.toNat = balMarginNat qty M.markPrice M.mmBps M.minMm)
    (hImEq : im.toNat = balMarginNat qty M.markPrice M.imBps M.minMm)
    (hHFields : H.totalMm = mm ∧ H.totalIm = im ∧ H.totalLockedMm = mm)
    (hCapFit : H.capital.toNat + mm.toNat < 2 ^ 64)
    (hImOk : im.toNat ≤ H.capital.toNat + mm.toNat)
    (room : StackRoom u 320) :
    ∃ t, requirePortfolioIm p (STACK_MEM_HI - 48) curSlot u = .ok () t ∧
      Below u t (fun _ => False) ∧ StackStep u t 320 := by
  have pf : PFrame d m p := by
    rcases hP with rfl | rfl
    · exact qf.pfL
    · exact qf.pfS
  let L := openedLeg M mktKey side qty mm im curSlot
  have hMmNat := newMarginNat_bal_eq L M M.mmBps hSide hPos hBal
  have hImNat := newMarginNat_bal_eq L M M.imBps hSide hPos hBal
  have hPost : (M.lastOracleSlot != curSlot ||
      (if (M.lastOracleSlot == curSlot) = true then (1 : UInt8) else 0) == 1) = true := by
    cases hEq : (M.lastOracleSlot == curSlot)
    · simp [bne, hEq]
    · simp [bne, hEq]
  have hFits : SyncFits L M H :=
    syncFits_bal_general hSide hPos hBal hNotFit (hMmEq ▸ mm.toNat_lt) (hImEq ▸ im.toNat_lt)
      ⟨hHFields.1.symm, hHFields.2.1.symm, hHFields.2.2.symm⟩ (hHFields.2.2 ▸ hCapFit)
  obtain ⟨hSup, hSupMkt⟩ := suppliedLiveLeg_slot0 qf hP hSpArgs hBelow hMktNz hDataPtr hMktArr
    hFc0 hFc8 hFc16 (hL0.symm ▸ hMktKey) hMktOwn hMktSz (hM.symm ▸ hMagic) (hL0.symm ▸ hSide)
    (hL0.symm ▸ hPos) (congrArg Leg.bankruptMark hL0) (hL0.symm ▸ hM.symm ▸ rfl) (hM.symm ▸ hFresh)
    (hL0.symm ▸ hM.symm ▸ hPost) (hL0.symm ▸ hM.symm ▸ hMmEq.trans hMmNat.symm)
    (hL0.symm ▸ hM.symm ▸ hH.symm ▸ hFits)
  obtain ⟨t, hRun, -, -⟩ := requirePortfolioIm_slot0_exists pf.vp (by decide) (room.mono (by omega))
    (congrArg Leg.lastRefreshSlot hL0) (congrArg Leg.bankruptMark hL0)
    (hL0.symm ▸ UInt64.le_refl mm) (fun j hj hne => congrArg Leg.active (hLo j hj hne)) hSup
    (hL0.symm ▸ hSupMkt.symm ▸ hDataPtr.symm ▸ hM.symm ▸ hImEq.trans hImNat.symm)
    (hH.symm ▸ hHFields.2.2.symm ▸ hCapFit)
    (hH.symm ▸ hHFields.2.1.symm ▸ hHFields.2.2.symm ▸ hImOk)
  obtain ⟨hB, hSt⟩ := requirePortfolioIm_below pf room hRun
  exact ⟨t, hRun, hB, hSt⟩

/-- Phase 1 of `tradeCore` (`mode = 0`): allocates slot 0 on both flat portfolios, checks
sides, runs both `settleAndRefreshLeg` calls, and runs no-op `applyExecSpread` at mark. -/
theorem open_mode0_alloc_settle {d m pL pS mktKeyPtr : Ptr} (qf : QuadFrame d m pL pS)
    {qty curSlot : UInt64} {s : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    {mktKey : Pubkey}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hHL : PortfolioHeader.read s pL = HL) (hHS : PortfolioHeader.read s pS = HS)
    (hLL : ∀ j : UInt64, j.toNat < 8 → Leg.read s (legPtrAt pL j) = zeroLeg)
    (hLS : ∀ j : UInt64, j.toNat < 8 → Leg.read s (legPtrAt pS j) = zeroLeg)
    (hMkSpan : SpanValid mktKeyPtr 32)
    (hMkDisjL : spansDisjoint mktKeyPtr 32 pL PflOff.size)
    (hMkDisjS : spansDisjoint mktKeyPtr 32 pS PflOff.size)
    (hMkVal : readPubkey s mktKeyPtr = mktKey)
    (room : StackRoom s 200) :
    let flatL := { allocFlatLeg M.marketId mktKey with
      lastRefreshSlot := curSlot
      postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 }
    ∃ s1 s2 s3 t,
      findOrAllocLegSlot pL mktKeyPtr M.marketId s = .ok 0 s1 ∧
      findOrAllocLegSlot pS mktKeyPtr M.marketId s1 = .ok 0 s2 ∧
      (Leg.read s2 (legPtrAt pL 0)).side = SIDE_FLAT ∧
      (Leg.read s2 (legPtrAt pS 0)).side = SIDE_FLAT ∧
      settleAndRefreshLeg d m pL 0 curSlot false s2 = .ok 0 s3 ∧
      settleAndRefreshLeg d m pS 0 curSlot false s3 = .ok 0 t ∧
      applyExecSpread m pL pS qty M.markPrice true t = .ok () t ∧
      Below s t (QuadWall d m pL pS) ∧ t.stackSp = s.stackSp ∧
      Dex.read t d = D ∧ Market.read t m = M ∧
      PortfolioHeader.read t pL = HL ∧ PortfolioHeader.read t pS = HS ∧
      Leg.read t (legPtrAt pL 0) = flatL ∧ Leg.read t (legPtrAt pS 0) = flatL ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pL j) = zeroLeg) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pS j) = zeroLeg) := by
  dsimp only
  have cL0 : Ctx s s d m pL (legPtrAt pL 0) D M HL zeroLeg :=
    ⟨hD, hM, hHL, hLL 0 (by decide), MemStackOr.refl s _⟩
  obtain ⟨s1, hAlL, sp1, cL1⟩ := findOrAllocLegSlot_empty0_exists qf.pfL cL0
    (fun j hj => (congrArg Leg.active (hLL j hj)).trans rfl) mktKeyPtr hMkSpan hMkDisjL M.marketId
  obtain ⟨-, -, -, hOthL1, -, hMem1, -, -⟩ := findOrAllocLegSlot_pres qf.pfL mktKeyPtr M.marketId hAlL
  have hTri1 : MemBelowSpOr s s1 (TriWall d m pL) := hMem1.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inr h)
  obtain ⟨hHS1, hLS1, -, -⟩ := pfl_unchanged_of_memBelowSpOr qf room.2 hTri1
  have hMk1 : readPubkey s1 mktKeyPtr = mktKey :=
    (readPubkey_eq_of_mem_agree (Nat.le_of_lt hMkSpan.2) fun i hi =>
      (hMem1.read_eq_of_disj hMkSpan hMkSpan.1 room.2
        (fun _ hx hp => not_inSpan_of_spansDisjoint hMkDisjL hp hx) i hi).symm).trans hMkVal
  have cS1 : Ctx s1 s1 d m pS (legPtrAt pS 0) D M HS zeroLeg :=
    ⟨cL1.rd, cL1.rm, hHS1.trans hHS, (hLS1 0 (by decide)).trans (hLS 0 (by decide)), MemStackOr.refl s1 _⟩
  obtain ⟨s2, hAlS, sp2, cS2⟩ := findOrAllocLegSlot_empty0_exists qf.pfS cS1
    (fun j hj => (congrArg Leg.active ((hLS1 j hj).trans (hLS j hj))).trans rfl)
    mktKeyPtr hMkSpan hMkDisjS M.marketId
  obtain ⟨-, -, -, hOthS2, -, hMem2, -, -⟩ := findOrAllocLegSlot_pres qf.pfS mktKeyPtr M.marketId hAlS
  have hTri2 : MemBelowSpOr s1 s2 (TriWall d m pS) := hMem2.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inr h)
  obtain ⟨hHL2, hLL2, -, -⟩ := pfl_unchanged_of_memBelowSpOr (quadSymm qf) (sp1 ▸ room.2) hTri2
  have hLL2_0 : Leg.read s2 (legPtrAt pL 0) = allocFlatLeg M.marketId mktKey :=
    (hLL2 0 (by decide)).trans (hMkVal ▸ cL1.rl)
  have hLS2_0 : Leg.read s2 (legPtrAt pS 0) = allocFlatLeg M.marketId mktKey := hMk1 ▸ cS2.rl
  have hRm2 : StackRoom s2 112 := (room.mono (by omega)).of_sp_eq (sp2.trans sp1)
  have cL2 : Ctx s2 s2 d m pL (legPtrAt pL 0) D M HL (allocFlatLeg M.marketId mktKey) :=
    ⟨cS2.rd, cS2.rm, hHL2.trans cL1.rh, hLL2_0, MemStackOr.refl s2 _⟩
  obtain ⟨s3, hSetL, sp3, cL3⟩ := settleAndRefreshLeg_flat0_exists qf.pfL curSlot cL2 rfl rfl rfl rfl rfl rfl
  have hFr3 := settleAndRefreshLeg_frame qf.pfL (by decide : (0 : UInt64).toNat < 8)
    (hRm2.mono (by omega)) hSetL
  obtain ⟨hHS3, hLS3, -, -⟩ := pfl_unchanged_of_memBelowSpOr qf hRm2.2 hFr3.mem
  have hOthL3 : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s3 (legPtrAt pL j) = zeroLeg := by
    intro j hj hne
    have hP := (settleAndRefreshLeg_pres qf.pfL (by decide) curSlot
      (hLL2_0.symm ▸ (by decide : (1 : UInt8) ≠ 0))
      (hRm2.mono (by omega)) hSetL).2.2.2.2.1 j hj hne
    exact hP.trans ((hLL2 j hj).trans ((hOthL1 j hj hne).trans (hLL j hj)))
  have hRm3 : StackRoom s3 56 := (hRm2.mono (by omega)).of_sp_eq sp3
  have cS3 : Ctx s3 s3 d m pS (legPtrAt pS 0) D M HS (allocFlatLeg M.marketId mktKey) :=
    ⟨cL3.rd, cL3.rm, hHS3.trans cS2.rh, (hLS3 0 (by decide)).trans hLS2_0, MemStackOr.refl s3 _⟩
  obtain ⟨s4, hSetS, sp4, cS4⟩ := settleAndRefreshLeg_flat0_exists qf.pfS curSlot cS3 rfl rfl rfl rfl rfl rfl
  have hFr4 := settleAndRefreshLeg_frame qf.pfS (by decide : (0 : UInt64).toNat < 8) hRm3 hSetS
  obtain ⟨hHL4, hLL4, -, -⟩ := pfl_unchanged_of_memBelowSpOr (quadSymm qf) hRm3.2 hFr4.mem
  have hOthS4 : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s4 (legPtrAt pS j) = zeroLeg := by
    intro j hj hne
    have hActS : (Leg.read s3 (legPtrAt pS 0)).active ≠ 0 :=
      ((hLS3 0 (by decide)).trans hLS2_0).symm ▸ (by decide : (1 : UInt8) ≠ 0)
    have hP := (settleAndRefreshLeg_pres qf.pfS (by decide) curSlot hActS hRm3 hSetS).2.2.2.2.1 j hj hne
    exact hP.trans ((hLS3 j hj).trans ((hOthS2 j hj hne).trans ((hLS1 j hj).trans (hLS j hj))))
  have hSpr : applyExecSpread m pL pS qty M.markPrice true s4 = .ok () s4 :=
    applyExecSpread_at_mark cS4.rm
  have hB1 : Below s s1 (QuadWall d m pL pS) := below_triL hTri1 (sp1 ▸ Nat.le_refl _)
  have hB2 : Below s1 s2 (QuadWall d m pL pS) := below_triS hTri2 (sp2 ▸ Nat.le_refl _)
  have hB3 : Below s2 s3 (QuadWall d m pL pS) := below_triL hFr3.mem hFr3.stack.2
  have hB4 : Below s3 s4 (QuadWall d m pL pS) := below_triS hFr4.mem hFr4.stack.2
  exact ⟨s1, s2, s3, s4, hAlL, hAlS, congrArg Leg.side hLL2_0, congrArg Leg.side hLS2_0,
    hSetL, hSetS, hSpr, ((hB1.trans hB2).trans hB3).trans hB4, sp4.trans (sp3.trans (sp2.trans sp1)),
    cS4.rd, cS4.rm, hHL4.trans cL3.rh, cS4.rh, (hLL4 0 (by decide)).trans cL3.rl, cS4.rl,
    fun j hj hne => (hLL4 j hj).trans (hOthL3 j hj hne), hOthS4⟩

/-- Credits slot 0 on `pA` (preserving `pB` and slots `1..7` of `pA`) on a balanced market. -/
theorem credit_bal_slot0_quad {d m pA pB : Ptr} (qf : QuadFrame d m pA pB)
    {side : UInt8} {qty curSlot fee : UInt64} {s : SvmState} {D : Dex} {M M0 : Market}
    {H : PortfolioHeader} {mktKey : Pubkey}
    (hSide : side ≠ SIDE_FLAT) (hQtyPos : 0 < qty.toNat)
    (hFeeEq : fee.toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (hCapGeFee : tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ H.capital.toNat)
    (hNotFit : (qty.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmFit : balMarginNat qty M.markPrice M.mmBps M.minMm < 2 ^ 64)
    (hImFit : balMarginNat qty M.markPrice M.imBps M.minMm < 2 ^ 64)
    (hMmLeCap : balMarginNat qty M.markPrice M.mmBps M.minMm ≤
      H.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (hH0 : H.totalMm = 0 ∧ H.totalIm = 0 ∧ H.totalLockedMm = 0)
    (hActFit : M0.activeLegs.toNat + 1 < 2 ^ 64)
    (hM0Eq : M0.markPrice = M.markPrice ∧ M0.mmBps = M.mmBps ∧ M0.imBps = M.imBps ∧
      M0.minMm = M.minMm ∧ M0.lastOracleSlot = M.lastOracleSlot ∧
      M0.kLong = M.kLong ∧ M0.kShort = M.kShort)
    (hBal : (if side = SIDE_LONG then M0.oiLong else M0.oiShort) = qty ∧
      (if side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort) = qty)
    (room : StackRoom s 40)
    (hD : Dex.read s d = D) (hM : Market.read s m = M0)
    (hHA : PortfolioHeader.read s pA = { H with capital := H.capital - fee })
    (hLA0 : Leg.read s (legPtrAt pA 0) =
      { allocFlatLeg M.marketId mktKey with
        lastRefreshSlot := curSlot
        postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 }) :
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ s1, creditLegRaw m pA 0 side qty curSlot s = .ok () s1 ∧
      Below s s1 (QuadWall d m pA pB) ∧ StackStep s s1 40 ∧
      Dex.read s1 d = D ∧ Market.read s1 m = { M0 with activeLegs := M0.activeLegs + 1 } ∧
      PortfolioHeader.read s1 pA = openedHdr H fee mm im ∧
      PortfolioHeader.read s1 pB = PortfolioHeader.read s pB ∧
      Leg.read s1 (legPtrAt pA 0) = openedLeg M mktKey side qty mm im curSlot ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s1 (legPtrAt pA j) = Leg.read s (legPtrAt pA j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s1 (legPtrAt pB j) = Leg.read s (legPtrAt pB j)) := by
  let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
  let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
  let M1 : Market := { M0 with activeLegs := M0.activeLegs + 1 }
  let H0 : PortfolioHeader := { H with capital := H.capital - fee }
  let flat := { allocFlatLeg M.marketId mktKey with
    lastRefreshSlot := curSlot
    postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 }
  let L1 : Leg := { flat with
    side := side, entryK := if side = SIDE_LONG then M0.kLong else M0.kShort, rawBasis := qty }
  obtain ⟨hMp, hMmB, hImB, hMin, hOr, hKl, hKs⟩ := hM0Eq
  have hCapSub : (H.capital - fee).toNat = H.capital.toNat - fee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hFeeEq.symm ▸ hCapGeFee))
  have hMmEq : newMarginNat L1 M1 M1.mmBps = balMarginNat qty M.markPrice M.mmBps M.minMm := by
    have h := newMarginNat_bal_eq L1 M1 M1.mmBps hSide hQtyPos hBal
    simpa [M1, hMp, hMmB, hMin] using h
  have hImEq : newMarginNat L1 M1 M1.imBps = balMarginNat qty M.markPrice M.imBps M.minMm := by
    have h := newMarginNat_bal_eq L1 M1 M1.imBps hSide hQtyPos hBal
    simpa [M1, hMp, hImB, hMin] using h
  have hSync : SyncFits L1 M1 H0 := by
    refine syncFits_bal_open (L := L1) (M := M1) (H := H0) hSide hQtyPos hBal ?_ ?_ ?_ ⟨rfl, rfl, rfl⟩ hH0
    · simpa [M1, hMp] using hNotFit
    · simpa [M1, hMp, hMmB, hMin] using hMmFit
    · simpa [M1, hMp, hImB, hMin] using hImFit
  have c0 : Ctx s s d m pA (legPtrAt pA 0) D M0 H0 flat := ⟨hD, hM, hHA, hLA0, .refl s _⟩
  obtain ⟨s1, hCr, st1, c1⟩ := creditLegRaw_flat0_exists qf.pfL side qty curSlot c0 room rfl rfl rfl rfl rfl
    hH0 hSide hQtyPos hActFit
    ⟨hSync, hMmEq.symm ▸ (by change _ ≤ (H.capital - fee).toNat
                             rw [hCapSub, hFeeEq]
                             exact hMmLeCap)⟩
  obtain ⟨-, -, -, -, hOth, hMp1, -, -⟩ := creditLegRaw_pres qf.pfL (by decide) side qty curSlot
    (hLA0.symm ▸ (by decide : (1 : UInt8) ≠ 0)) room hCr
  obtain ⟨hHB1, hLB1, -, -⟩ :=
    pfl_unchanged_of_memBelowSpOr qf room.2 (hMp1.weaken (Nat.le_refl _) fun _ h => Or.inr h)
  refine ⟨s1, hCr, below_mpL hMp1 st1.2, st1, c1.rd, c1.rm, ?_, hHB1, ?_, hOth, hLB1⟩
  · rw [c1.rh]
    change { H0 with
      capital := H0.capital - UInt64.ofNat (newMarginNat L1 M1 M1.mmBps)
      totalLockedMm := UInt64.ofNat (newMarginNat L1 M1 M1.mmBps)
      totalMm := UInt64.ofNat (newMarginNat L1 M1 M1.mmBps)
      totalIm := UInt64.ofNat (newMarginNat L1 M1 M1.imBps) } = _
    rw [hMmEq, hImEq]
    rfl
  · rw [c1.rl]
    change { L1 with
      cachedMm := UInt64.ofNat (newMarginNat L1 M1 M1.mmBps)
      cachedIm := UInt64.ofNat (newMarginNat L1 M1 M1.imBps)
      lastRefreshSlot := curSlot, bankruptMark := 0
      postOracle := if (M0.lastOracleSlot == curSlot) = true then 1 else 0
      lockedMm := UInt64.ofNat (newMarginNat L1 M1 M1.mmBps) } = _
    rw [hMmEq, hImEq, hOr]
    simp [L1, flat, allocFlatLeg, openedLeg, hKl, hKs]

/-- Runs `requirePortfolioIm` on an `openedHdr`/`openedLeg` slot-0 portfolio. -/
theorem run_im_opened_slot0 {d m pL pS p mktSlot progIdPtr : Ptr} (qf : QuadFrame d m pL pS)
    (hp : p = pL ∨ p = pS) {side : UInt8} (hSide : side ≠ SIDE_FLAT) {qty curSlot fee : UInt64}
    {sArgs s : SvmState} {M M1 : Market} {H : PortfolioHeader} {mktKey : Pubkey}
    (hQtyPos : 0 < qty.toNat) (hSpArgs : sArgs.stackSp = STACK_MEM_HI - 88)
    (hBelow : Below sArgs s (QuadWall d m pL pS)) (hMktNz : mktSlot ≠ 0)
    (hDataPtr : AccountView.dataPtr mktSlot = m) (hMktArr : sArgs.readU64 (STACK_MEM_HI - 8) = mktSlot)
    (hFc0 : sArgs.readU64 (STACK_MEM_HI - 48 + 0) = progIdPtr)
    (hFc8 : sArgs.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8)
    (hFc16 : sArgs.readU64 (STACK_MEM_HI - 48 + 16) = 1)
    (hMeta : ∀ u, Below sArgs u (QuadWall d m pL pS) →
      readPubkey u (AccountView.keyPtr mktSlot) = mktKey ∧
      readPubkey u (AccountView.ownerPtr mktSlot) = readPubkey u progIdPtr ∧
      u.readU64 (mktSlot + ABI.accDataLenOffset) = Market.size)
    (hM : Market.read s m = M1)
    (hH : PortfolioHeader.read s p = openedHdr H fee
      (UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm))
      (UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)))
    (hL0 : Leg.read s (legPtrAt p 0) = openedLeg M mktKey side qty
      (UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm))
      (UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)) curSlot)
    (hLo : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s (legPtrAt p j) = zeroLeg)
    (hMagic : M.magic = MAGIC_MARKET)
    (hFresh : (if curSlot ≥ M.lastOracleSlot then curSlot - M.lastOracleSlot else 0) ≤ M.maxStaleness)
    (hM1Eq : M1.magic = M.magic ∧ M1.marketId = M.marketId ∧ M1.markPrice = M.markPrice ∧
      M1.mmBps = M.mmBps ∧ M1.imBps = M.imBps ∧ M1.minMm = M.minMm ∧
      M1.lastOracleSlot = M.lastOracleSlot ∧ M1.maxStaleness = M.maxStaleness ∧
      M1.kLong = M.kLong ∧ M1.kShort = M.kShort)
    (hBal : (if side = SIDE_LONG then M1.oiLong else M1.oiShort) = qty ∧
      (if side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort) = qty)
    (hNotFit : (qty.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hFeeEq : fee.toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (hMmFit : balMarginNat qty M.markPrice M.mmBps M.minMm < 2 ^ 64)
    (hImFit : balMarginNat qty M.markPrice M.imBps M.minMm < 2 ^ 64)
    (hCapGeFee : tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ H.capital.toNat)
    (hMmLeCap : balMarginNat qty M.markPrice M.mmBps M.minMm ≤
      H.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (hImLeCap : balMarginNat qty M.markPrice M.imBps M.minMm ≤
      H.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (room : StackRoom s 320) :
    ∃ t, requirePortfolioIm p (STACK_MEM_HI - 48) curSlot s = .ok () t ∧
      Below s t (fun _ => False) ∧ StackStep s t 320 := by
  let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
  let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
  obtain ⟨hMg, hId, hMp, hMmB, hImB, hMin, hOr, hSt, hKl, hKs⟩ := hM1Eq
  have hMmNat : mm.toNat = balMarginNat qty M.markPrice M.mmBps M.minMm := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMmFit]
  have hImNat : im.toNat = balMarginNat qty M.markPrice M.imBps M.minMm := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hImFit]
  have hCapSub : (H.capital - fee).toNat = H.capital.toNat - fee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hFeeEq.symm ▸ hCapGeFee))
  have hCapAdd : (H.capital - fee - mm).toNat + mm.toNat = H.capital.toNat - fee.toNat := by
    have hLe : mm ≤ H.capital - fee := UInt64.le_iff_toNat_le.mpr (by
      rw [hCapSub, hMmNat, hFeeEq]
      exact hMmLeCap)
    rw [UInt64.toNat_sub_of_le _ _ hLe, hCapSub]
    have hGe := UInt64.le_iff_toNat_le.mp hLe
    rw [hCapSub] at hGe
    omega
  have hL0' : Leg.read s (legPtrAt p 0) = openedLeg M1 mktKey side qty mm im curSlot :=
    hL0.trans (by simp [openedLeg, hId, hOr, hKl, hKs, mm, im])
  have hFresh' : (if M1.lastOracleSlot ≤ curSlot then curSlot - M1.lastOracleSlot else 0) ≤
      M1.maxStaleness := by
    simpa only [hOr, hSt, ge_iff_le] using hFresh
  have hMetaS := hMeta s hBelow
  exact run_im_bal_slot0 qf hp hSide hQtyPos hSpArgs hBelow hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16
    hMetaS.1 hMetaS.2.1 hMetaS.2.2 hM hH hL0' hLo (hMg.trans hMagic) hFresh'
    hBal (by simpa [hMp] using hNotFit) (by simpa [hMp, hMmB, hMin] using hMmNat)
    (by simpa [hMp, hImB, hMin] using hImNat) ⟨rfl, rfl, rfl⟩
    (by change (H.capital - fee - mm).toNat + mm.toNat < 2 ^ 64
        rw [hCapAdd]
        have := H.capital.toNat_lt
        omega)
    (by change im.toNat ≤ (H.capital - fee - mm).toNat + mm.toNat
        rw [hCapAdd, hImNat, hFeeEq]
        exact hImLeCap) room

/-- Runs `getClockSlot` and `checkOracleFresh` from `sArgs` (`stackSp = STACK_MEM_HI - 88`). -/
theorem tradeCore_clock_fresh {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {curSlot : UInt64} {sArgs : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    (hSpArgs : sArgs.stackSp = STACK_MEM_HI - 88) (hSlotArgs : sArgs.slot = curSlot)
    (hD : Dex.read sArgs d = D) (hM : Market.read sArgs m = M)
    (hHL : PortfolioHeader.read sArgs pL = HL) (hHS : PortfolioHeader.read sArgs pS = HS)
    (hFresh : (if curSlot ≥ M.lastOracleSlot then curSlot - M.lastOracleSlot else 0) ≤ M.maxStaleness) :
    ∃ sClk, Core.Kernels.getClockSlot sArgs = .ok curSlot sClk ∧
      checkOracleFresh m curSlot sClk = .ok () sClk ∧
      Below sArgs sClk (QuadWall d m pL pS) ∧ StackRoom sClk 3960 ∧
      Dex.read sClk d = D ∧ Market.read sClk m = M ∧
      PortfolioHeader.read sClk pL = HL ∧ PortfolioHeader.read sClk pS = HS ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read sClk (legPtrAt pL j) = Leg.read sArgs (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read sClk (legPtrAt pS j) = Leg.read sArgs (legPtrAt pS j)) := by
  have hRmArgs : StackRoom sArgs 4000 := ⟨hSpArgs ▸ by decide, hSpArgs ▸ by decide⟩
  obtain ⟨_, sClk, hClkEx, hClkRd, -⟩ :=
    fwd_getClockSlot sArgs (hRmArgs.mono (by omega)) (hSpArgs ▸ by decide)
  have hClk : Core.Kernels.getClockSlot sArgs = .ok curSlot sClk := by
    unfold Core.Kernels.getClockSlot
    obtain ⟨_, _, a, rest⟩ := (bind_ok_iff ..).mp hClkEx.run
    obtain ⟨_, _, r, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨chk, next⟩ := SvmPeel.bind_require_ok rest
    exact bind_step a (bind_step r (bind_step (guard chk)
      (by simpa only [LeanSVM.loadU64, u64_add_0, hSlotArgs, hClkRd] using next)))
  obtain ⟨-, stClk, memClk, -⟩ := getClockSlot_stepB (hRmArgs.mono (by omega)) hClk
  have hQClk := MemBelowBoundOr.quad_unchanged qf hRmArgs.2 memClk
  have hMClk : Market.read sClk m = M := hQClk.2.1.trans hM
  refine ⟨sClk, hClk, ?_, ⟨memClk.weaken (Nat.le_refl _) fun _ h => h.elim, stClk.2⟩,
    stClk.room_after hRmArgs, hQClk.1.trans hD, hMClk, hQClk.2.2.1.trans hHL, hQClk.2.2.2.1.trans hHS,
    hQClk.2.2.2.2.1, hQClk.2.2.2.2.2.1⟩
  unfold checkOracleFresh
  exact bind_step (fieldRun Market.lastOracleSlot hMClk)
    (bind_step (fieldRun Market.maxStaleness hMClk) (guard (decide_eq_true hFresh)))

#print axioms run_im_bal_slot0
#print axioms open_mode0_alloc_settle

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeOpenPhases."

end Percolator.Verify.TypedTradeOpenPhases
