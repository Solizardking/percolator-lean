import Percolator.Verify.AbstractExactCoreSpecLiqModel
import Percolator.Verify.TypedLiqPhases
import LeanSVM.Verify.Hygiene
/-!
# Exact refinement of the leg-slot sub-kernels of Liquidate / ClearDeadLeg (Issue #171, keystone)

`syncLegMargins`, `debitLegRaw`, `creditLegRaw`, `freeLegIfEmpty`, and the pre-CPI part of the
liquidation fee block, each pinned once to its pure model (`syncH` / `syncL`, `debitM` / `debitL`,
`creditM` / `creditL`, `freeL`, `feeD` / `feeH` / `feeL`).
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiqLeg
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.TypedLiqPhases
open Percolator.Verify.AbstractKernelInvPfl

variable {d m p : Ptr} {i : UInt64} {s0 s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}

/-- `syncLegMargins` refines `syncH` / `syncL` exactly. -/
theorem syncLegMargins_exact (pf : PFrame d m p) (hi : i.toNat < 8) (curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (h : syncLegMargins m p i curSlot s = .ok () s') :
    Ctx s0 s' d m p (legPtrAt p i) D M (syncH M H L) (syncL curSlot M H L) ∧
    LockFacts L.lockedMm (marginOf L M M.mmBps) H.capital H.totalLockedMm ∧ StackStep s s' 40 := by
  obtain ⟨newMm, newIm, hMm, hIm, c', lf, -⟩ :=
    syncLegMargins_spec pf hi curSlot s s' c.rd c.rm c.rh c.rl hSp h
  obtain rfl := u64_eq_ofNat hMm
  obtain rfl := u64_eq_ofNat hIm
  exact ⟨c.trans c', lf, syncLegMargins_stack pf hi curSlot s s' hSp h⟩

/-- `debitLegRaw` refines `debitM` / `debitL` followed by the margin sync, exactly. -/
theorem debitLegRaw_exact (pf : PFrame d m p) (hi : i.toNat < 8) (rawSub curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (h : debitLegRaw m p i rawSub curSlot s = .ok () s') :
    Ctx s0 s' d m p (legPtrAt p i) D (debitM M L rawSub) (syncH (debitM M L rawSub) H (debitL L rawSub))
      (syncL curSlot (debitM M L rawSub) H (debitL L rawSub)) ∧
    (L.rawBasis - rawSub = 0 → 1 ≤ M.activeLegs.toNat) ∧ StackStep s s' 40 := by
  have f := pf.leg hi
  have stk := debitLegRaw_stack pf hi s s' hSp h
  unfold debitLegRaw at h
  ctx_peel_step h
  setL Leg.read_after_set_rawBasis
  have hsp := storeU64_sp hk
  by_cases hz : L.rawBasis - rawSub = 0
  · simp only [debitM, debitL, hz, beq_self_eq_true, ↓reduceIte] at h ⊢
    setL Leg.read_after_set_side
    have hsp := (storeU8_sp hk).trans hsp
    sbM Market.read_after_sub_activeLegs
    have hsp := (kSubU64At_sp hk).trans hsp
    rw [hz] at c
    exact ⟨(syncLegMargins_exact pf hi curSlot c (hSp.of_sp_eq hsp) h).1, fun _ => ro, stk⟩
  · simp only [debitM, debitL, hz, beq_iff_eq, ↓reduceIte] at h ⊢
    exact ⟨(syncLegMargins_exact pf hi curSlot c (hSp.of_sp_eq hsp) h).1, fun hx => hx.elim, stk⟩

/-- The side-selected `K` load of `creditLegRaw` reads `kSideOf`. -/
theorem read_kSide {mk : Ptr} {t : SvmState} {N : Market} (hM : Market.read t mk = N) (side : UInt8) :
    t.readU64 (mk + (if side == SIDE_LONG then Market.kLongOff else Market.kShortOff)) = kSideOf N side := by
  unfold kSideOf
  by_cases hs : (side == SIDE_LONG) = true
  · rw [ite_eq_left hs, ite_eq_left hs]
    exact congrArg Market.kLong hM
  · rw [ite_eq_right hs, ite_eq_right hs]
    exact congrArg Market.kShort hM

/-- `creditLegRaw` refines `creditM` / `creditL` followed by the margin sync, exactly. -/
theorem creditLegRaw_exact (pf : PFrame d m p) (hi : i.toNat < 8) (side : UInt8) (rawAdd curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (h : creditLegRaw m p i side rawAdd curSlot s = .ok () s') :
    Ctx s0 s' d m p (legPtrAt p i) D (creditM M L) (syncH (creditM M L) H (creditL M L side rawAdd))
      (syncL curSlot (creditM M L) H (creditL M L side rawAdd)) ∧
    L.rawBasis.toNat + rawAdd.toNat < 2 ^ 64 ∧ StackStep s s' 40 := by
  have f := pf.leg hi
  have stk := creditLegRaw_stack pf hi s s' hSp h
  unfold creditLegRaw at h
  ctx_peel_step h
  by_cases hz : L.side = SIDE_FLAT
  · simp only [creditM, creditL, hz, beq_self_eq_true, ↓reduceIte] at h ⊢
    setL Leg.read_after_set_side
    have hsp := storeU8_sp hk
    replace h := SvmPeel.bind_loadU64_ok h
    rw [read_kSide c.rm] at h
    setL Leg.read_after_set_entryK
    have hsp := (storeU64_sp hk).trans hsp
    adX Market.read_after_add_activeLegs vm wM rm
    have hsp := (kAddU64AtErr_sp hk).trans hsp
    adX Leg.read_after_add_rawBasis vl wL rl
    have hsp := (kAddU64AtErr_sp hk).trans hsp
    exact ⟨(syncLegMargins_exact pf hi curSlot c (hSp.of_sp_eq hsp) h).1, by omega, stk⟩
  · simp only [creditM, creditL, hz, beq_iff_eq, ↓reduceIte] at h ⊢
    adX Leg.read_after_add_rawBasis vl wL rl
    have hsp := kAddU64AtErr_sp hk
    exact ⟨(syncLegMargins_exact pf hi curSlot c (hSp.of_sp_eq hsp) h).1, by omega, stk⟩

/-- `freeLegIfEmpty` refines `freeL` exactly and frames every other record. -/
theorem freeLegIfEmpty_exact (pf : PFrame d m p) (hi : i.toNat < 8)
    (q : SlotPost d m p i s0 s D M H L) (h : freeLegIfEmpty p i s = .ok () s') :
    SlotPost d m p i s0 s' D M H (freeL L) ∧ s'.stackSp = s.stackSp := by
  obtain ⟨-, hz, hk, ho, hh, hd, hm⟩ := freeLegIfEmpty_spec pf i hi s s' h
  rw [q.rl] at hz hk
  refine ⟨⟨hd.trans q.rd, hm.trans q.rm, hh.trans q.rh, ?_, fun j hj hne => (ho j hj hne).trans
    (q.others j hj hne)⟩, (release_effect (pf.leg hi).vl h).stack⟩
  unfold freeL
  by_cases hr : L.active ≠ 0 ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.posPnl = 0 ∧ L.lockedMm = 0
  · rw [ite_eq_left hr]
    exact hz hr
  · rw [ite_eq_right hr, hk hr]
    exact q.rl

/-- The liquidation fee block refines `feeD` / `feeH` / `feeL` exactly up to its SPL transfer CPI. -/
theorem liqFeeBlock_exact (pf : PFrame d m p) (hi : i.toNat < 8) (fee : UInt64) (t1 t2 t3 t4 t5 : Ptr)
    {sF : SvmState} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (h : liqFeeBlock d p (legPtrAt p i) H.capital L.lockedMm fee t1 t2 t3 t4 t5 s = .ok () sF) :
    (fee = 0 ∧ sF = s) ∨
    (0 < fee.toNat ∧ ∃ sD : SvmState,
      Ctx s0 sD d m p (legPtrAt p i) (feeD D fee) M (feeH H fee) (feeL H L fee) ∧
      fee.toNat ≤ D.totalCapital.toNat ∧ fee.toNat ≤ D.vaultBalance.toNat ∧
      (0 < (fee - feeFree fee H.capital).toNat →
        (fee - feeFree fee H.capital).toNat ≤ H.totalLockedMm.toNat) ∧
      sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee D.decimals TAG_DEX_VAULT t5 D.vaultBump sD =
        .ok () sF) := by
  have f := pf.leg hi
  unfold liqFeeBlock at h
  refine if hp : fee > 0 then Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, ?_⟩ else
    Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp (by simpa only [hp, ↓reduceIte] using h)).2⟩
  have hsp : s.stackSp = s.stackSp := rfl
  by_cases hf : feeFree fee H.capital > 0
  all_goals by_cases hl : fee - feeFree fee H.capital > 0
  all_goals simp only [feeFree, minU] at hf hl
  all_goals simp only [hp, hf, hl, ↓reduceIte] at h
  iterate 2
    setH PortfolioHeader.read_after_set_capital
    have hsp := (storeU64_sp hk).trans hsp
    rotate_left
  iterate 2
    setL Leg.read_after_set_lockedMm
    have hsp := (storeU64_sp hk).trans hsp
    sbH PortfolioHeader.read_after_sub_totalLockedMm
    have hsp := (kSubU64At_sp hk).trans hsp
    rotate_left 2
  all_goals
    sbD Dex.read_after_sub_totalCapital
    have hsp := (kSubU64At_sp hk).trans hsp
    sbD Dex.read_after_sub_vaultBalance
    have hsp := (kSubU64At_sp hk).trans hsp
    getD Dex.get_decimals_ok_iff
    getD Dex.get_vaultBump_ok_iff
    refine ⟨_, ?_, ‹_›, ‹_›, ?_, hsp, h⟩
  all_goals
    simp only [feeD, feeH, feeL, feeFree, minU]
    first
    | (intro hpos
       first
       | assumption
       | exact absurd (u64_pos_iff.mpr hpos) hl)
    | (try rw [u64_eq_zero_of_not_pos hl] at c
       try rw [u64_eq_zero_of_not_pos hl]
       try rw [u64_eq_zero_of_not_pos hf] at c
       try rw [u64_eq_zero_of_not_pos hf]
       try simp only [UInt64.sub_zero] at c
       try simp only [UInt64.sub_zero]
       exact c)

end Percolator.Verify.AbstractExactCoreSpecLiqLeg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiqLeg."
