import Percolator.Verify.AbstractLiqMultiExistsF
import Percolator.Verify.AbstractExactCoreSpecLiqClose

namespace Percolator.Verify.AbstractLiqMultiExistsG

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownTrace AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqForwardHelpers AbstractKernelInvPfl
  AbstractLiqMultiExistsA AbstractLiqMultiExistsB AbstractLiqMultiExistsC AbstractLiqMultiExistsD
  AbstractLiqMultiExistsF AbstractExactCoreSpecLiqModel
/-- Constructive `adlActive` execution on any active balanced-OI market (`M.oiLong = M.oiShort`),
supporting both the ADL haircut path and the `ADL_MIN`-floor wind-down transition. -/
theorem multiLeg_adlActive_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 48)
    (side : UInt8) (hs : side = SIDE_LONG ∨ side = SIDE_SHORT) (rawClose : UInt64)
    (hr : rawClose.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hBal : M.oiLong = M.oiShort) (hOiL : M.oiLong.toNat ≤ M.rawBasisLong.toNat)
    (hOiS : M.oiShort.toNat ≤ M.rawBasisShort.toNat) :
    ∃ eff t, TypedLiqPhases.adlActive m side rawClose s = .ok () t ∧
      Ctx s0 t d m p (legPtrAt p i) D (adlActiveM M side rawClose eff) H L ∧ StackStep s t 48 := by
  have f := pf.leg hi
  have hMinOi : (if M.oiLong < M.oiShort then M.oiLong else M.oiShort) = M.oiLong := by simp [hBal]
  have hOiSide : (if side = SIDE_LONG then M.oiLong else M.oiShort) = M.oiLong := by simp [hBal]
  have hL : ∀ (c : UInt8) (a b : UInt64), (if (side == c) = true then a else b) = if side = c then a else b := by simp
  obtain ⟨effProp, s1, hPropRun, hEffLe, hEffMul, hPropMem, hPropStep⟩ := proportionalOiForRawU64_run_pub rawClose
    (if side = SIDE_LONG then M.oiLong else M.oiShort)
    (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) (room.mono (by omega)) hr
  have c1 := c.stackOnly f hPropMem
  have room1 : StackRoom s1 40 := hPropStep.room_after (room.mono (by omega))
  let eff := if effProp < M.oiLong then effProp else M.oiLong
  have hEffEq : eff = effProp := if h : effProp < M.oiLong then ite_eq_left h else
    (ite_eq_right h).trans (UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.not_lt.mp h) (hOiSide ▸ hEffLe)))
  have hEffLeOi : eff.toNat ≤ M.oiLong.toNat := hEffEq ▸ hOiSide ▸ hEffLe
  let rL' := M.rawBasisLong - if side = SIDE_LONG then rawClose else 0
  let rS' := M.rawBasisShort - if side = SIDE_SHORT then rawClose else 0
  have hrL : (if side = SIDE_LONG then rawClose else 0).toNat ≤ M.rawBasisLong.toNat := by
    rcases hs with rfl | rfl
    · simpa only [↓reduceIte] using hr
    · simp [SIDE_LONG, SIDE_SHORT]
  have hrS : (if side = SIDE_SHORT then rawClose else 0).toNat ≤ M.rawBasisShort.toNat := by
    rcases hs with rfl | rfl
    · simp [SIDE_LONG, SIDE_SHORT]
    · simpa only [show SIDE_SHORT ≠ SIDE_LONG by decide, ↓reduceIte] using hr
  let remOi := M.oiLong - eff
  let sameSideRem := if side = SIDE_LONG then rL' else rS'
  let bf := adlBelowFloor M side rawClose eff
  have hBfEq : bf = ((eff == M.oiLong && decide (sameSideRem > 0)) || (decide (eff < M.oiLong) &&
      ((decide (rL' > 0) && decide (wdAdl remOi rL' < ADL_MIN)) ||
       (decide (rS' > 0) && decide (wdAdl remOi rS' < ADL_MIN))))) := by
    dsimp only [bf, adlBelowFloor, sameSideRem, rL', rS', remOi]
    rw [hMinOi]
  obtain ⟨s2, hAdlL, hMemL, hStepL⟩ := deriveAdl_run_pub remOi rL' (room1.mono (by omega))
  have room2 : StackRoom s2 32 := hStepL.room_after (room1.mono (by omega))
  obtain ⟨sB, hAdlS, hMemS, hStepS⟩ := deriveAdl_run_pub remOi rS' (room2.mono (by omega))
  have cB := (c1.stackOnly f hMemL).stackOnly f hMemS
  have roomB : StackRoom sB 24 := (hStepL.trans hStepS).room_after (room1.mono (by omega))
  have evalPrefix : ∀ {u : SvmState}, _ → TypedLiqPhases.adlActive m side rawClose s = .ok () u := fun htail => by
    unfold TypedLiqPhases.adlActive
    refine bind_step (fieldRun Market.oiLong c.rm) (bind_step (fieldRun Market.oiShort c.rm)
      (bind_step (fieldRun Market.rawBasisLong c.rm) (bind_step (fieldRun Market.rawBasisShort c.rm) ?_)))
    rw [hMinOi, hL, hL]
    refine bind_step hPropRun ?_
    rw [hL, hL]
    refine bind_step (checkedSub64_succeeds M.rawBasisLong _ _ s1 hrL)
      (bind_step (checkedSub64_succeeds M.rawBasisShort _ _ s1 hrS) ?_)
    rw [hL]
    exact bind_step hAdlL (bind_step hAdlS htail)
  obtain ⟨t, hrun⟩ : ∃ t, TypedLiqPhases.adlActive m side rawClose s = .ok () t := by
    by_cases hbf : bf = true
    · obtain ⟨s4, hWd, hsp4, c4⟩ := ctx_set_Market_status f cB STATUS_WINDDOWN
      obtain ⟨t, hClose, -⟩ :=
        close_wd_run_pub f c4 side rawClose ((roomB.mono (by omega)).of_sp_eq hsp4) (by simpa using hr)
      exact ⟨t, evalPrefix ((congrFun (ite_eq_left (hBfEq ▸ hbf)) sB).trans (bind_step hWd hClose))⟩
    · have hReq : (M.oiLong - eff <= rL' && M.oiShort - eff <= rS') = true := by
        dsimp only [rL', rS']
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hEffLeOi),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hBal ▸ hEffLeOi)),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrL),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrS)]
        rcases hs with rfl | rfl
        · simp only [↓reduceIte, show SIDE_LONG ≠ SIDE_SHORT by decide, UInt64.toNat_zero, Nat.sub_zero] at hEffMul hr ⊢
          exact ⟨sub_oi_le_sub_raw hOiL (hEffEq ▸ hEffMul), by omega⟩
        · simp only [↓reduceIte, show SIDE_SHORT ≠ SIDE_LONG by decide, UInt64.toNat_zero, Nat.sub_zero] at hEffMul hr ⊢
          exact ⟨by omega, sub_oi_le_sub_raw hOiS (hEffEq ▸ hEffMul)⟩
      obtain ⟨s4, h4, hsp4, c4⟩ := ctx_set_Market_oiLong f cB (M.oiLong - eff)
      obtain ⟨s5, h5, hsp5, c5⟩ := ctx_set_Market_oiShort f c4 (M.oiShort - eff)
      obtain ⟨s6, h6, hsp6, c6⟩ := ctx_set_Market_rawBasisLong f c5 rL'
      obtain ⟨s7, h7, hsp7, c7⟩ := ctx_set_Market_rawBasisShort f c6 rS'
      have room7 : StackRoom s7 16 := (roomB.mono (by omega)).of_sp_eq (by rw [hsp7, hsp6, hsp5, hsp4])
      obtain ⟨s8, hAdl1, hMem1, hStep1⟩ := deriveAdl_run_pub (M.oiLong - eff) rL' (room7.mono (by omega))
      obtain ⟨s9, h9, hsp9, c9⟩ := ctx_set_Market_adlLong f (c7.stackOnly f hMem1) (wdAdl (M.oiLong - eff) rL')
      obtain ⟨s10, hAdl2, hMem2, -⟩ := deriveAdl_run_pub (M.oiShort - eff) rS'
        ((hStep1.room_after (room7.mono (by omega))).of_sp_eq hsp9)
      obtain ⟨t, h11, -⟩ := ctx_set_Market_adlShort f (c9.stackOnly f hMem2) (wdAdl (M.oiShort - eff) rS')
      exact ⟨t, evalPrefix ((congrFun (ite_eq_right (hBfEq ▸ hbf)) sB).trans (bind_step (guard hReq) (bind_step h4
        (bind_step h5 (bind_step h6 (bind_step h7 (bind_step hAdl1 (bind_step h9 (bind_step hAdl2 h11)))))))))⟩
  obtain ⟨ct, -, -, -, -, hst⟩ := AbstractExactCoreSpecLiqClose.adlActive_exact f side rawClose c room hrun
  have hM : adlM side M rawClose = adlActiveM M side rawClose (adlEff side M rawClose) :=
    hs.elim (fun h => h ▸ rfl) fun h => h ▸ rfl
  exact ⟨_, t, hrun, hM ▸ ct, hst.mono (by omega)⟩
private theorem legSum_single_le {s : SvmState} {p : Ptr} (f : Leg → UInt64) {i : UInt64} (hi : i.toNat < 8) :
    (f (Leg.read s (legPtrAt p i))).toNat ≤ Specs.legSum f s p := by
  have h := list_sum_map_split_mem (List.range 8) List.nodup_range
    (fun k => (f (Leg.read s (legPtrAt p (UInt64.ofNat k)))).toNat) (List.mem_range.mpr hi)
  simp only [UInt64.ofNat_toNat] at h
  unfold Specs.legSum
  omega
private theorem legSum_pair_le {s : SvmState} {p : Ptr} (f : Leg → UInt64) {i j : UInt64} (hi : i.toNat < 8)
    (hj : j.toNat < 8) (hne : j ≠ i) :
    (f (Leg.read s (legPtrAt p i))).toNat + (f (Leg.read s (legPtrAt p j))).toNat ≤ Specs.legSum f s p := by
  let g := fun k => (f (Leg.read s (legPtrAt p (UInt64.ofNat k)))).toNat
  have a := list_sum_map_split_mem (List.range 8) List.nodup_range g (List.mem_range.mpr hi)
  have b := list_sum_map_split_mem ((List.range 8).erase i.toNat) (List.Nodup.erase _ List.nodup_range) g
    ((List.mem_erase_of_ne fun e => hne (UInt64.toNat_inj.mp e)).mpr (List.mem_range.mpr hj))
  simp only [g, UInt64.ofNat_toNat] at a b
  unfold Specs.legSum
  omega
theorem coherent_single_le_totals {s : SvmState} {p : Ptr} (coh : PortfolioMarginCoherent s p) {i : UInt64}
    (hi : i.toNat < 8) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedMm.toNat ≤ (PortfolioHeader.read s p).totalMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedIm.toNat ≤ (PortfolioHeader.read s p).totalIm.toNat :=
  ⟨coh.lockExact.symm ▸ legSum_single_le Leg.lockedMm hi, coh.mmExact.symm ▸ legSum_single_le Leg.cachedMm hi,
   coh.imExact.symm ▸ legSum_single_le Leg.cachedIm hi⟩
theorem coherent_leg_le_totals {s : SvmState} {p : Ptr} (coh : PortfolioMarginCoherent s p) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat + (Leg.read s (legPtrAt p j)).lockedMm.toNat ≤
      (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedMm.toNat + (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤
      (PortfolioHeader.read s p).totalMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedIm.toNat + (Leg.read s (legPtrAt p j)).cachedIm.toNat ≤
      (PortfolioHeader.read s p).totalIm.toNat :=
  ⟨coh.lockExact.symm ▸ legSum_pair_le Leg.lockedMm hi hj hne,
   coh.mmExact.symm ▸ legSum_pair_le Leg.cachedMm hi hj hne,
   coh.imExact.symm ▸ legSum_pair_le Leg.cachedIm hi hj hne⟩
theorem activeLegCount_after_zero {s sPost : SvmState} {p : Ptr} {i : UInt64} (hi : i.toNat < 8)
    (hopen : legIsOpen (Leg.read s (legPtrAt p i)) = true) (hzero : Leg.read sPost (legPtrAt p i) = zeroLeg)
    (hoth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read sPost (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLegCount sPost p + 1 = activeLegCount s p := by
  let fS : Nat → Nat := fun k => if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat k))) then 1 else 0
  let fP : Nat → Nat := fun k => if legIsOpen (Leg.read sPost (legPtrAt p (UInt64.ofNat k))) then 1 else 0
  have spS := list_sum_map_split_mem (List.range 8) List.nodup_range fS (List.mem_range.mpr hi)
  have spP := list_sum_map_split_mem (List.range 8) List.nodup_range fP (List.mem_range.mpr hi)
  have hS : fS i.toNat = 1 := by simp [fS, UInt64.ofNat_toNat, hopen]
  have hP : fP i.toNat = 0 := by simp [fP, UInt64.ofNat_toNat, hzero, show legIsOpen zeroLeg = false by decide]
  have hEr : ((List.range 8).erase i.toNat).map fP = ((List.range 8).erase i.toNat).map fS :=
    List.map_congr_left fun k hk => by
      have hk8 := List.mem_range.mp (List.mem_of_mem_erase hk)
      have heq := hoth (UInt64.ofNat k) (Specs.ofNat_lt8 hk8)
        (Specs.ofNat_ne hk8 fun e => List.Nodup.not_mem_erase List.nodup_range (e ▸ hk))
      simp only [fP, fS, heq]
  change ((List.range 8).map fP).sum + 1 = ((List.range 8).map fS).sum
  rw [spS, spP, hS, hP, hEr]
  omega
theorem multiLeg_sibFacts_of_settled {d m p : Ptr} (pf : PFrame d m p) {mkt : AccountView}
    {pid slot trailStart trailCnt i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i)
    {s0 sIn u : SvmState} {D : Dex} {M M' : Market} {H' : PortfolioHeader} {L' : Leg}
    (cu : Ctx s0 u d m p (legPtrAt p i) D M' H' L') (wU : MemStackOr sIn u (Op17Wall d m p (legPtrAt p i)))
    (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn) (hmData : m = AccountView.dataPtr mkt)
    (hmEq : hsib.mkt_j = mkt)
    (hmFields : M'.magic = M.magic ∧ M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧
      M'.lastOracleSlot = M.lastOracleSlot ∧ M'.maxStaleness = M.maxStaleness ∧ M'.markPrice = M.markPrice ∧
      M'.imBps = M.imBps ∧ M'.mmBps = M.mmBps ∧ M'.minMm = M.minMm ∧ M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧
      M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort)
    (hmIn : Market.read sIn m = M)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
      inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) → ¬ Op17Wall d m p (legPtrAt p i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32)
    (hMmB : (Leg.read sIn (legPtrAt p j)).cachedMm.toNat ≤ H'.totalMm.toNat)
    (hImB : (Leg.read sIn (legPtrAt p j)).cachedIm.toNat ≤ H'.totalIm.toNat)
    (hLkB : (Leg.read sIn (legPtrAt p j)).lockedMm.toNat ≤ H'.totalLockedMm.toNat)
    (hCapB : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) :
    LiveMarketFacts p (legPtrAt p j) mkt pid slot u := by
  obtain ⟨hMag, hKL, hKS, hSlot, hStale, hMark, hImB', hMmB', hMinMm, hOiL, hOiS, hRawL, hRawS⟩ := hmFields
  obtain ⟨vl, own, sz, magic, os, pos, bk, entry, oracle, post, mm, fits⟩ := hsib.facts
  have hmktU : Market.read u (AccountView.dataPtr mkt) = M' := hmData ▸ cu.rm
  have hmIn' : Market.read sIn (AccountView.dataPtr mkt) = M := hmData ▸ hmIn
  have hLegU : Leg.read u (legPtrAt p j) = Leg.read sIn (legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl wU fun _ hx => legPtrAt_disj_op17Wall pf hi hj hne hx
  have hOwnU := memStackOr_readPubkey wU mktHdrValid.2.1 fun _ hx => mktHdr _ (Or.inr (Or.inl hx))
  have hPidU := memStackOr_readPubkey wU mktHdrValid.2.2.2 fun _ hx => mktHdr _ (Or.inr (Or.inr (Or.inr hx)))
  have hLenU := memStackOr_readU64 wU mktHdrValid.2.2.1 fun _ hx => mktHdr _ (Or.inr (Or.inr (Or.inl hx)))
  rw [hmEq] at own sz magic entry oracle post mm fits
  rw [hmIn'] at magic entry oracle post mm fits
  have hcachedIm : (Leg.read sIn (legPtrAt p j)).cachedIm.toNat =
      newMarginNat (Leg.read sIn (legPtrAt p j)) M M.imBps := by simpa only [hmEq, hmIn'] using hsib.cachedImEq
  have hgeM : H'.totalMm ≥ (Leg.read sIn (legPtrAt p j)).cachedMm := UInt64.le_iff_toNat_le.mpr hMmB
  have hgeI : H'.totalIm ≥ (Leg.read sIn (legPtrAt p j)).cachedIm := UInt64.le_iff_toNat_le.mpr hImB
  have ⟨_, hmNew, hFits'⟩ := syncFits_transfer (L' := Leg.read sIn (legPtrAt p j)) (M' := M') (H' := H')
    fits rfl rfl hMark hMinMm hMmB' hImB' hOiL hOiS hRawL hRawS
    (Nat.lt_of_le_of_lt (by
      rw [ite_eq_left hgeM, UInt64.toNat_sub_of_le _ _ hgeM, ← mm]
      omega) H'.totalMm.toNat_lt)
    (Nat.lt_of_le_of_lt (by
      rw [ite_eq_left hgeI, UInt64.toNat_sub_of_le _ _ hgeI, ← hcachedIm]
      omega) H'.totalIm.toNat_lt) hLkB hCapB
  have hK : kSideOf (Leg.read sIn (legPtrAt p j)) M' = kSideOf (Leg.read sIn (legPtrAt p j)) M := by
    simp [TypedGeneralLiveness.kSideOf, hKL, hKS]
  have hOracle : (if slot ≥ M'.lastOracleSlot then slot - M'.lastOracleSlot else 0) ≤ M'.maxStaleness :=
    hSlot ▸ hStale ▸ oracle
  exact ⟨vl, hOwnU.trans (own.trans hPidU.symm), hLenU.trans sz, hmktU.symm ▸ hMag.symm ▸ magic, hLegU ▸ os,
    hLegU ▸ pos, hLegU ▸ bk, hLegU ▸ hmktU ▸ hK ▸ entry, hmktU.symm ▸ hOracle, hLegU ▸ hmktU ▸ hSlot ▸ post,
    hLegU ▸ hmktU ▸ (hmNew M'.mmBps) ▸ hMmB' ▸ mm, hLegU ▸ hmktU ▸ cu.rh ▸ hFits'⟩

end Percolator.Verify.AbstractLiqMultiExistsG

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsG."
