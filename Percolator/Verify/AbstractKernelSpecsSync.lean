/-
  Percolator.Verify.AbstractKernelSpecsSync
  `syncLegMargins`: per-leg margin refresh, lock rebalance and cached-margin sums.
-/
import Percolator.Verify.AbstractKernelSpecsRealize
namespace Percolator.Core.Kernels.Specs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels

def effNat (L : Leg) (M : Market) : Nat :=
  if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0 else
    let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
    let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
    if raw = 0 then 0 else if oi ≥ raw then L.rawBasis.toNat
      else (L.rawBasis.toNat * oi.toNat + raw.toNat - 1) / raw.toNat
def newMarginNat (L : Leg) (M : Market) (bps : UInt64) : Nat :=
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  if (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧
      marginAdlFloorNat (effNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat M.minMm.toNat < M.minMm.toNat
  then M.minMm.toNat else marginAdlFloorNat (effNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat M.minMm.toNat
def lockRebal (oldLock newMm cap tlm : UInt64) : UInt64 × UInt64 × UInt64 :=
  if oldLock > newMm then (newMm, cap + (oldLock - newMm), tlm - (oldLock - newMm))
  else if newMm > oldLock then
    (if minU (newMm - oldLock) cap > 0
     then (oldLock + minU (newMm - oldLock) cap, cap - minU (newMm - oldLock) cap, tlm + minU (newMm - oldLock) cap)
     else (oldLock, cap, tlm))
  else (oldLock, cap, tlm)
def LockFacts (oldLock newMm cap tlm : UInt64) : Prop :=
  (lockRebal oldLock newMm cap tlm).2.1.toNat + (lockRebal oldLock newMm cap tlm).2.2.toNat = cap.toNat + tlm.toNat ∧
  (lockRebal oldLock newMm cap tlm).2.2.toNat + oldLock.toNat = tlm.toNat + (lockRebal oldLock newMm cap tlm).1.toNat
theorem newMargin_toNat {L : Leg} {M : Market} {bps eff n0 newMm : UInt64} (heff : eff.toNat = effNat L M)
    (hq : n0.toNat = marginAdlFloorNat eff.toNat (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat M.markPrice.toNat bps.toNat M.minMm.toNat)
    (hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
            then M.minMm else n0) = newMm) : newMm.toNat = newMarginNat L M bps := by
  grind [effNat, newMarginNat]
theorem tot_nat {tot old new : UInt64} (hn : (if tot ≥ old then tot - old else 0).toNat + new.toNat < 2 ^ 64)
    (hle : old.toNat ≤ tot.toNat) :
    ((if tot ≥ old then tot - old else 0) + new).toNat + old.toNat = tot.toNat + new.toNat := by
  grind
set_option hygiene false in
local macro "peel_k " e:ident hq:ident hs:ident " := " t:term : tactic => `(tactic| (
  ctx_peel h
  bdn $e _ hk
  obtain ⟨$hq, $hs⟩ := $t
  have c := c.stackOnly f ($hs).2.1))
theorem syncLegMargins_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    ∃ newMm newIm : UInt64, newMm.toNat = newMarginNat L M M.mmBps ∧ newIm.toNat = newMarginNat L M M.imBps ∧
      Ctx s s' d m p (legPtrAt p slotIdx) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm,
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm,
                 capital := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                 lockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm newMm H.capital H.totalLockedMm ∧
      (L.cachedMm.toNat ≤ H.totalMm.toNat →
        ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm).toNat + L.cachedMm.toNat =
          H.totalMm.toNat + newMm.toNat) ∧
      (L.cachedIm.toNat ≤ H.totalIm.toNat →
        ((if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm).toNat + L.cachedIm.toNat =
          H.totalIm.toNat + newIm.toNat) ∧
      (∃ sm : SvmState, StackStep s sm 40) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  obtain ⟨e1, e2⟩ := read_mkt_oi c.rm L.side
  unfold syncLegMargins at h
  peel_k eff hqEff hs := activeEffQty_spec (hSp.mono (by omega)) hk
  peel_k newMm0 hq1 hs1 := computeMarginWithAdlFloor_spec (hs.1.room_after (hSp.mono (by omega))) hk
  peel_k newIm0 hq2 hs2 := computeMarginWithAdlFloor_spec ((hs.1.trans hs1.1).room_after hSp) hk
  rw [e1, e2] at hqEff hq1 hq2
  have hq0 : eff.toNat = effNat L M := by grind [effNat, UInt64.pos_iff_ne_zero]
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (newMm0 < M.minMm)) = true
    then M.minMm else newMm0) = newMm at h
  generalize hNI : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (newIm0 < M.minMm)) = true
    then M.minMm else newIm0) = newIm at h
  ctx_peel h
  refine ⟨newMm, newIm, newMargin_toNat hq0 hq1 hNM, newMargin_toNat hq0 hq2 hNI, and_assoc.mp
    ⟨?_, tot_nat (by assumption), tot_nat (by assumption), _, (hs.1.trans hs1.1).trans hs2.1⟩⟩
  have hm := minU_toNat (newMm - L.lockedMm) H.capital
  simp only [LockFacts, lockRebal, minU] at hm ⊢
  by_cases hA : L.lockedMm > newMm
  case' neg =>
    by_cases hB : newMm > L.lockedMm
    case' pos => by_cases hT : (if newMm - L.lockedMm < H.capital then newMm - L.lockedMm else H.capital) > 0
  all_goals
    simp only [*, ↓reduceIte] at h ⊢
    ctx_peel h
    try simp only [hT, ↓reduceIte] at h ⊢
    ctx_peel h
    try fin
    try
      obtain ⟨r, w⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl h
      have c := c.wL f (by decide) (by decide) (c.rl ▸ r) w
    exact ⟨by simpa using c, by u64_arith, by u64_arith⟩
theorem ceilSat_frame {a b d q : UInt64} {s s' : SvmState}
    (h : mulDiv64CeilSat a b d s = .ok q s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [mulDiv64CeilSat]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)
theorem margin_frame {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') (hSp : StackRoom s 16) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  svm_symexec +split h using [computeMarginWithAdlFloor, computeMarginReq]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)

theorem syncLegMargins_frame {d m p : Ptr} (pf : PFrame d m p) {slotIdx curSlot : UInt64} (hi : slotIdx.toNat < 8)
    {s s' : SvmState} (h : syncLegMargins m p slotIdx curSlot s = .ok () s') (hSp : StackRoom s 40) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(p, PflOff.size), (legPtrAt p slotIdx, Leg.size)]) s s' ∧
      StackStep s s' 40 := by
  have vp := pf.vp
  have vl := (pf.leg hi).vl
  svm_symexec +split h using [syncLegMargins, activeEffQty, effQtyCeil, margin_frame]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by svm_step_compose)
def legSum (f : Leg → UInt64) (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat).sum
abbrev sumCachedMm (s : SvmState) (p : Ptr) : Nat := legSum Leg.cachedMm s p
abbrev sumCachedIm (s : SvmState) (p : Ptr) : Nat := legSum Leg.cachedIm s p
abbrev sumLockedMm (s : SvmState) (p : Ptr) : Nat := legSum Leg.lockedMm s p
theorem sum_update (g g' : Nat → Nat) (i : Nat) :
    ∀ n, i < n → (∀ j, j < n → j ≠ i → g' j = g j) →
      ((List.range n).map g').sum + g i = ((List.range n).map g).sum + g' i := by
  intro n hi h
  simpa only [TypedArrayAuto.natSum_eq_list_sum] using TypedArrayAuto.natSum_update g g' hi h
theorem le_sum (g : Nat → Nat) (i : Nat) (hi : i < 8) : g i ≤ ((List.range 8).map g).sum :=
  TypedArrayAuto.natSum_eq_list_sum g 8 ▸ TypedArrayAuto.elem_le_natSum g hi
theorem ofNat_toNat' {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat = j :=
  UInt64.toNat_ofNat_of_lt' (show j < 2 ^ 64 by omega)
theorem legSum_ge (f : Leg → UInt64) (s : SvmState) (p : Ptr) {i : UInt64} (hi : i.toNat < 8) :
    (f (Leg.read s (legPtrAt p i))).toNat ≤ legSum f s p := by
  simpa only [UInt64.ofNat_toNat, legSum] using
    le_sum (fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat) i.toNat hi
theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by rwa [ofNat_toNat' hj]
theorem ofNat_ne {j : Nat} {i : UInt64} (hj : j < 8) (hne : j ≠ i.toNat) : UInt64.ofNat j ≠ i :=
  fun e => hne (by rw [← e, ofNat_toNat' hj])
theorem legSum_upd (f : Leg → UInt64) {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D M H L) :
    legSum f s' p + (f (Leg.read s (legPtrAt p i))).toNat =
      legSum f s p + (f (Leg.read s' (legPtrAt p i))).toNat := by
  simpa only [UInt64.ofNat_toNat, legSum] using sum_update _
    (fun j => (f (Leg.read s' (legPtrAt p (UInt64.ofNat j)))).toNat) i.toNat 8 hi
    (fun j hj hne => congrArg (f · |>.toNat) (Ctx.other_leg pf hi (ofNat_lt8 hj) (ofNat_ne hj hne).symm c))
theorem syncLegMargins_sums {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    ((PortfolioHeader.read s p).totalMm.toNat = sumCachedMm s p →
      (PortfolioHeader.read s' p).totalMm.toNat = sumCachedMm s' p) ∧
    ((PortfolioHeader.read s p).totalIm.toNat = sumCachedIm s p →
      (PortfolioHeader.read s' p).totalIm.toNat = sumCachedIm s' p) ∧
    ((PortfolioHeader.read s p).totalLockedMm.toNat = sumLockedMm s p →
      (PortfolioHeader.read s' p).totalLockedMm.toNat = sumLockedMm s' p) ∧
    (PortfolioHeader.read s' p).capital.toNat + (PortfolioHeader.read s' p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨newMm, newIm, -, -, c, hLF, hMt, hIt, -⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  have hsum (gf : Leg → UInt64) (oldTot newTot : UInt64)
      (hNew : newTot.toNat + (gf (Leg.read s (legPtrAt p slotIdx))).toNat =
        oldTot.toNat + (gf (Leg.read s' (legPtrAt p slotIdx))).toNat) (hT : oldTot.toNat = legSum gf s p) :
      newTot.toNat = legSum gf s' p := by grind [legSum_upd gf pf hi c]
  rw [c.rl] at hsum
  refine ⟨fun hT => c.rh ▸ hsum Leg.cachedMm _ _ (hMt (hT ▸ legSum_ge Leg.cachedMm s p hi)) hT,
    fun hT => c.rh ▸ hsum Leg.cachedIm _ _ (hIt (hT ▸ legSum_ge Leg.cachedIm s p hi)) hT,
    fun hT => c.rh ▸ hsum Leg.lockedMm _ _ hLF.2 hT, c.rh ▸ hLF.1,
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
/-! ### 11. `settleFirewallLoss` -/
end Percolator.Core.Kernels.Specs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Kernels.Specs."
