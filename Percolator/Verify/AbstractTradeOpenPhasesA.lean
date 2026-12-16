import Percolator.Verify.AbstractTradeOpenStep
import LeanSVM.Verify.Hygiene

/-!
Reusable phase helpers for constructive `Core.Kernels.tradeCore`: `QuadFrame` framing lemmas,
balanced pure helpers (`postAdlRawAddU64_empty`, `deriveAdlU64_bal`, `legCloseCap_bal`), and
single-leg `run_im_bal_slot0`.
-/

namespace Percolator.Verify.AbstractTradeOpenPhases

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractLiqMode1ExistsB
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeChainKernels
open Percolator.Verify.TypedTradeChainPrefix Percolator.Verify.AbstractTradeOpenCore
open Percolator.Verify.TypedTradeSharedKernels Percolator.Verify.AbstractTradeOpenStep

/-- Swaps `pL` and `pS` inside a `QuadFrame`. -/
theorem quadSymm {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) : QuadFrame d m pS pL :=
  ⟨qf.pfS, qf.pfL, spansDisjoint_symm qf.disjLS⟩
/-- Weakens `MemBelowSpOr s t (TriWall d m pL)` to `Below s t (QuadWall d m pL pS)`. -/
theorem below_triL {d m pL pS : Ptr} {s t : SvmState}
    (hm : MemBelowSpOr s t (TriWall d m pL)) (hd : t.stackSp.toNat ≤ s.stackSp.toNat) :
    Below s t (QuadWall d m pL pS) :=
  ⟨hm.weaken (Nat.le_refl _) fun _ h => h.imp_right (Or.imp_right Or.inl), hd⟩
/-- Weakens `MemBelowSpOr s t (TriWall d m pS)` to `Below s t (QuadWall d m pL pS)`. -/
theorem below_triS {d m pL pS : Ptr} {s t : SvmState}
    (hm : MemBelowSpOr s t (TriWall d m pS)) (hd : t.stackSp.toNat ≤ s.stackSp.toNat) :
    Below s t (QuadWall d m pL pS) :=
  ⟨hm.weaken (Nat.le_refl _) fun _ h => h.imp_right (Or.imp_right Or.inr), hd⟩
/-- Weakens `MemBelowSpOr s t (MktPflWall m pL)` to `Below s t (QuadWall d m pL pS)`. -/
theorem below_mpL {d m pL pS : Ptr} {s t : SvmState}
    (hm : MemBelowSpOr s t (MktPflWall m pL)) (hd : t.stackSp.toNat ≤ s.stackSp.toNat) :
    Below s t (QuadWall d m pL pS) :=
  ⟨hm.weaken (Nat.le_refl _) fun _ h => Or.inr (h.imp_right Or.inl), hd⟩
/-- `postAdlRawAddU64` on an empty side returns `qty` purely. -/
theorem postAdlRawAddU64_empty (qty : UInt64) (s : SvmState) :
    postAdlRawAddU64 qty 0 0 s = .ok qty s :=
  rfl
/-- `deriveAdlU64` on a balanced side (`oi = raw`) returns `ADL_ONE` purely. -/
theorem deriveAdlU64_bal (qty : UInt64) (s : SvmState) :
    deriveAdlU64 qty qty s = .ok ADL_ONE s := by
  simp [deriveAdlU64]
/-- `legCloseCap` on a balanced positive side (`raw = oi = rawB > 0`) returns `qty` purely. -/
theorem legCloseCap_bal {qty : UInt64} (hPos : 0 < qty.toNat) (s : SvmState) :
    legCloseCap qty qty qty s = .ok qty s := by
  have hNe : qty ≠ 0 := fun h => by simp [h] at hPos
  simp [legCloseCap, hNe]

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
  have pf : PFrame d m p := hP.elim (· ▸ qf.pfL) (· ▸ qf.pfS)
  let L := openedLeg M mktKey side qty mm im curSlot
  have hNew := (newMarginNat_bal_eq L M hSide hPos hBal).2
  have hPost : (M.lastOracleSlot != curSlot ||
      (if (M.lastOracleSlot == curSlot) = true then (1 : UInt8) else 0) == 1) = true := by
    cases hEq : (M.lastOracleSlot == curSlot)
    all_goals simp [bne, hEq]
  have hFits : SyncFits L M H :=
    syncFits_bal_general hSide hPos hBal hNotFit (hMmEq ▸ mm.toNat_lt) (hImEq ▸ im.toNat_lt)
      ⟨hHFields.1.symm, hHFields.2.1.symm, hHFields.2.2.symm⟩ (hHFields.2.2 ▸ hCapFit)
  obtain ⟨hSup, hSupMkt⟩ := suppliedLiveLeg_slot0 qf hP hSpArgs hBelow hMktNz hDataPtr hMktArr
    hFc0 hFc8 hFc16 (hL0.symm ▸ hMktKey) hMktOwn hMktSz (hM.symm ▸ hMagic) (hL0.symm ▸ hSide)
    (hL0.symm ▸ hPos) (congrArg Leg.bankruptMark hL0) (hL0.symm ▸ hM.symm ▸ rfl) (hM.symm ▸ hFresh)
    (hL0.symm ▸ hM.symm ▸ hPost) (hL0.symm ▸ hM.symm ▸ hMmEq.trans (hNew _).symm)
    (hL0.symm ▸ hM.symm ▸ hH.symm ▸ hFits)
  obtain ⟨t, hRun, -, -⟩ := requirePortfolioIm_slot0_exists pf.vp (by decide) (room.mono (by omega))
    (congrArg Leg.lastRefreshSlot hL0) (congrArg Leg.bankruptMark hL0)
    (hL0.symm ▸ UInt64.le_refl mm) (fun j hj hne => congrArg Leg.active (hLo j hj hne)) hSup
    (hL0.symm ▸ hSupMkt.symm ▸ hDataPtr.symm ▸ hM.symm ▸ hImEq.trans (hNew _).symm)
    (hH.symm ▸ hHFields.2.2.symm ▸ hCapFit)
    (hH.symm ▸ hHFields.2.1.symm ▸ hHFields.2.2.symm ▸ hImOk)
  exact ⟨t, hRun, requirePortfolioIm_below pf room hRun⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeOpenPhases."

end Percolator.Verify.AbstractTradeOpenPhases
