import Percolator.Verify.TypedOpenSettleEquity
import Percolator.Verify.AbstractCoreExactRules
namespace Percolator.Verify.AbstractLiqMode1Helpers2
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
  Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedOpenEquityKernels
  Percolator.Verify.TypedOpenSettleHelpers
/-- Allocation preserves portfolio equity and all sibling legs, initializes fresh slots to zero
rawBasis/posPnl/lockedMm/SIDE_FLAT, and binds `leg.market = mktKey` on both branches. -/
theorem findOrAllocLegSlot_equity {d m p key mid i : Ptr} (pf : PFrame d m p)
    {s t : SvmState} (h : findOrAllocLegSlot p key mid s = .ok i t) :
    i.toNat < 8 ∧ (Leg.read t (legPtrAt p i)).active ≠ 0 ∧ PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    Dex.read t d = Dex.read s d ∧ Market.read t m = Market.read s m ∧ memEqOutside t.mem s.mem (inSpan p PflOff.size) ∧
    t.stackSp = s.stackSp ∧ t.slot = s.slot ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    ((t = s ∧ readPubkey s (legPtrAt p i + Leg.marketOff) = readPubkey s key) ∨
      ((Leg.read s (legPtrAt p i)).active = 0 ∧ (Leg.read t (legPtrAt p i)).side = SIDE_FLAT ∧
       (Leg.read t (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read t (legPtrAt p i)).posPnl = 0 ∧
       (Leg.read t (legPtrAt p i)).lockedMm = 0)) := by
  have alloc := allocation_effect pf h
  refine ⟨alloc.bound, alloc.active, alloc.header, alloc.dex, alloc.market, alloc.memory,
    alloc.stack, alloc.slot, alloc.others, ?_⟩
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := findLegLoop_spec _ _ _ _ _ _ scan
  split at rest
  · svm_peel_body rest
    subst i t
    exact Or.inl ⟨rfl, by assumption⟩
  · obtain ⟨empty, scanned, emptyScan, tail⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨rfl, _, unused⟩ := findEmptySlotLoop_pure p _ 0 empty _ _ rfl emptyScan
    svm_step_one tail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    have vl := (pf.leg hi).vl
    svm_symexec tail
    subst i
    exact Or.inr ⟨unused hi, by svm_pres_close⟩
/-- `liqFeeBlock` deducts exact `liqFee` from `capital + totalLockedMm` and `capital + lockedMm`,
preserves all `posPnl` and sibling legs, and preserves `Market.read`. -/
theorem liqFeeBlock_equity {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cap lock fee : UInt64} {t1 t2 t3 t4 t5 : Ptr} {s t : SvmState} (hCap : (PortfolioHeader.read s p).capital = cap)
    (hLock : (Leg.read s (legPtrAt p i)).lockedMm = lock) (hLe : fee.toNat ≤ cap.toNat + lock.toNat)
    (hRun : liqFeeBlock d p (legPtrAt p i) cap lock fee t1 t2 t3 t4 t5 s = .ok () t) :
    (fee = 0 ∧ t = s) ∨
    (0 < fee.toNat ∧ ∃ u : SvmState,
      portfolioEquityState u p + fee.toNat = portfolioEquityState s p ∧
      legEquityState u p i + fee.toNat = legEquityState s p i ∧ Market.read u m = Market.read s m ∧
      (∀ j : UInt64, j.toNat < 8 → (Leg.read u (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
      MemStackOr s u (Wall d m p (legPtrAt p i)) ∧ u.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee (Dex.read s d).decimals
        TAG_DEX_VAULT t5 (Dex.read s d).vaultBump u = .ok () t) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  have h := hRun
  unfold liqFeeBlock at h
  by_cases hp : fee > 0
  · simp only [hp, ↓reduceIte] at h
    have hff := minU_toNat fee cap
    have hle : (feeFreeOf fee cap).toNat ≤ fee.toNat := show (minU fee cap).toNat ≤ _ from hff ▸ Nat.min_le_left _ _
    unfold minU at hff
    have hSplit : (feeFreeOf fee cap).toNat + (fee - feeFreeOf fee cap).toNat = fee.toNat :=
      u64_sub_toNat hle ▸ Nat.add_sub_cancel' hle
    have hCore : ∃ u : SvmState,
        (PortfolioHeader.read u p).capital.toNat + (feeFreeOf fee cap).toNat = cap.toNat ∧
        (PortfolioHeader.read u p).totalLockedMm.toNat + (fee - feeFreeOf fee cap).toNat =
          (PortfolioHeader.read s p).totalLockedMm.toNat ∧
        (Leg.read u (legPtrAt p i)).lockedMm.toNat + (fee - feeFreeOf fee cap).toNat = lock.toNat ∧
        (Leg.read u (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl ∧ Market.read u m = Market.read s m ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
        MemStackOr s u (Wall d m p (legPtrAt p i)) ∧ u.stackSp = s.stackSp ∧
        LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee (Dex.read s d).decimals
          TAG_DEX_VAULT t5 (Dex.read s d).vaultBump u = .ok () t := by
      by_cases hf : (if fee < cap then fee else cap) > 0
      all_goals by_cases hl : fee - (if fee < cap then fee else cap) > 0
      all_goals simp only [hf, hl, ↓reduceIte] at h
      iterate 2
        setH PortfolioHeader.read_after_set_capital
        have hSpCap := storeU64_sp hk
        rotate_left
      iterate 2
        setL Leg.read_after_set_lockedMm
        have hSpLk := storeU64_sp hk
        sbH PortfolioHeader.read_after_sub_totalLockedMm
        have hSpTot := subU64At_sp hk
        rotate_left 2
      all_goals
        sbD Dex.read_after_sub_totalCapital
        have hSpDc := subU64At_sp hk
        sbD Dex.read_after_sub_vaultBalance
        have hSpDv := subU64At_sp hk
        getD Dex.get_decimals_ok_iff
        getD Dex.get_vaultBump_ok_iff
        refine ⟨_, ?_, ?_, ?_, by rw [c.rl], c.rm, fun j hj ne => Ctx.other_leg pf hi hj ne.symm c,
          c.w, by grind only, h⟩
        all_goals
          first | rw [c.rh] | rw [c.rl]
          unfold feeFreeOf
          u64_arith
    obtain ⟨u, hUCap, hUTot, hULock, hUPnl, hUMkt, hUOth, hUW, hUSp, hUCpi⟩ := hCore
    have hPnlAll (j : UInt64) (hj : j.toNat < 8) :
        (Leg.read u (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl :=
      if hji : j = i then hji ▸ hUPnl else congrArg Leg.posPnl (hUOth j hj hji)
    refine Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, u, ?_, ?_, hUMkt, hPnlAll, hUOth, hUW, hUSp, hUCpi⟩
    · simp only [portfolioEquityState, sumPosPnl_eq_of_legs hPnlAll, hCap]
      omega
    · simp only [legEquityState, hCap, hLock, hUPnl]
      omega
  · simp only [hp, ↓reduceIte] at h
    exact Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp h).2⟩
/-- Memory above `STACK_MEM_HI` agreeing across a frame preserves `portfolioEquityState`
and `legEquityState`. -/
theorem equity_eq_of_memStackOr {p i : Ptr} (vp : SpanValid p PflOff.size) (hi : i.toNat < 8)
    {s t : SvmState} {W : Ptr → Prop} (frame : MemStackOr s t W) (clean : ∀ x, inSpan p PflOff.size x → ¬ W x) :
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    portfolioEquityState t p = portfolioEquityState s p ∧ legEquityState t p i = legEquityState s p i := by
  have hH := PortfolioHeader.read_eq_of_memStackOr (vp.mono (by decide)) frame
    fun x hx => clean x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩
  have hL (j : UInt64) (hj : j.toNat < 8) : Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid (AbstractKernelInvPfl.portfolio_frame vp) hj) frame
      fun x hx => clean x (Specs.legLayout.elemSpan_sub_totalSpan vp hj ((legLayout_ptr p j).symm ▸ hx))
  have hSum := sumPosPnl_eq_of_legs fun j hj => congrArg Leg.posPnl (hL j hj)
  exact ⟨hH, hL, by simp [portfolioEquityState, hH, hSum], by simp [legEquityState, hH, hL i hi]⟩
/-- A `verifyLegFreshAgainstMkt` call with `requireLocked = true` enforces `entryK = kSide`. -/
theorem verifyLegFreshAgainstMkt_entryK_eq {pfl lp pid cur : Ptr} {mkt : AccountView} {s t : SvmState}
    (h : verifyLegFreshAgainstMkt pfl lp mkt pid cur true s = .ok () t) :
    (Leg.read s lp).entryK =
      if (Leg.read s lp).side = SIDE_LONG then (Market.read s (AccountView.dataPtr mkt)).kLong
      else (Market.read s (AccountView.dataPtr mkt)).kShort := by
  obtain ⟨_, hEk, _⟩ | ⟨_, ⟨⟩, _⟩ := verifyLegFreshAgainstMkt_spec pfl lp mkt pid cur true s t h
  simpa only [Specs.kSideOf, beq_iff_eq] using hEk
/-- When `freshCtx` has `nArr = 1` and `mktArr[0] = mkt`, `verifyLegMktFresh ... true` on a leg
whose `leg.market = mkt.key` enforces `leg.entryK = kSide`! -/
theorem verifyLegMktFresh_entryK_eq {p lp freshCtx cur : Ptr} {mkt : AccountView} {s t : SvmState}
    (vm : SpanValid (AccountView.dataPtr mkt) Market.size) (hN : (FreshCtx.read s freshCtx).nArr = 1)
    (hM0 : s.readU64 ((FreshCtx.read s freshCtx).mktArr) = mkt)
    (hKey : readPubkey s (lp + Leg.marketOff) = readPubkey s (AccountView.keyPtr mkt))
    (h : verifyLegMktFresh p lp freshCtx cur true s = .ok () t) :
    (Leg.read s lp).entryK =
      if (Leg.read s lp).side = SIDE_LONG then (Market.read s (AccountView.dataPtr mkt)).kLong
      else (Market.read s (AccountView.dataPtr mkt)).kShort := by
  unfold verifyLegMktFresh at h
  svm_peel_body h
  simp only [hN, show (1 : UInt64) > 0 by decide, ↓reduceIte] at h
  obtain ⟨m1, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  unfold findMktInArrLoop at hFind
  simp only [show (0 : UInt64) < 1 by decide] at hFind
  replace hFind := SvmPeel.bind_loadU64_ok hFind
  rw [show (FreshCtx.read s freshCtx).mktArr + (0 : UInt64) * 8 = _ from u64_add_0 _, hM0] at hFind
  obtain ⟨bEq, _, hPeq, hRest⟩ := (bind_ok_iff ..).mp hFind
  obtain ⟨hb, rfl⟩ := (pubkeyEq_ok_iff ..).mp hPeq
  simp only [hKey.symm, decide_true] at hb
  subst hb
  simp only [↓reduceIte] at hRest
  have hMktNz : mkt ≠ 0 := fun hz => absurd (hz ▸ vm).1 (by decide)
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hRest
  simp only [bne_iff_ne, ne_eq, hMktNz, not_false_eq_true, ↓reduceIte, pure_bind] at h
  exact verifyLegFreshAgainstMkt_entryK_eq (bind_require_ok h).2
end Percolator.Verify.AbstractLiqMode1Helpers2
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1Helpers2."
