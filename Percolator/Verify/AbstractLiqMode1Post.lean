import Percolator.Verify.TypedLiqSettleSpec
import LeanSVM.Verify.Hygiene
/- Post-state lemmas for `debitLegRaw`, `freeLegIfEmpty` and `debitFreeK` (Issue #137): partial-liquidation
  post-equity, firewall self-sufficiency, and `capital + totalLockedMm` / `posPnl` preservation. -/
namespace Percolator.Verify.AbstractLiqMode1Post
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts Percolator.Core
  Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify Percolator.Verify.TypedLiqPhases
  Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqId Percolator.Verify.AbstractKernelInvPfl
  Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
private theorem newMargin_rem {L : Leg} {M : Market} {r : UInt64} (hSide : L.side ≠ SIDE_FLAT) (hr : r ≠ 0)
    (x : Nat) (hx : x = marginAdlFloorNat (effQtyCeilNat r.toNat (sideOi L.side M).toNat (sideRaw L.side M).toNat)
      (sideOi L.side M).toNat (sideRaw L.side M).toNat M.markPrice.toNat M.mmBps.toNat M.minMm.toNat)
    (hMin : M.minMm.toNat ≤ x) : newMarginNat { L with rawBasis := r } M M.mmBps = x := by
  have hEff : effNat { L with rawBasis := r } M =
      effQtyCeilNat r.toNat (sideOi L.side M).toNat (sideRaw L.side M).toNat := by
    unfold effNat effQtyCeilNat sideOi sideRaw
    simp only [hSide, hr, or_self, ↓reduceIte, ge_iff_le, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_zero]
  subst hx
  unfold newMarginNat
  rw [hEff]
  exact ite_eq_right fun hc => Nat.not_lt.mpr hMin hc.2
/-- Partial `debitLegRaw` (`rawSub < rawBasis`) preserves `MarginFieldsEq`, keeps `side`/`entryK`/`posPnl`, sets
    `rawBasis := rawBasis - rawSub` and `cachedMm := newMarginNat`, preserves `capital + lockedMm` and
    `capital + totalLockedMm`, and yields isolated-firewall self-sufficiency (`cachedMm' ≤ lockedMm' + posPnl'`). -/
theorem debitLegRaw_partial_post {d m p : Ptr} (pf : PFrame d m p) {i rawSub cur : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (room : StackRoom s 40) (hSide : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT)
    (hLt : rawSub.toNat < (Leg.read s (legPtrAt p i)).rawBasis.toNat)
    (hCapFit : (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat < 2 ^ 64)
    (hRun : debitLegRaw m p i rawSub cur s = .ok () t) :
    let L := Leg.read s (legPtrAt p i)
    let M := Market.read s m
    let L' := Leg.read t (legPtrAt p i)
    let H' := PortfolioHeader.read t p
    let remRaw := L.rawBasis - rawSub
    let remMm := marginAdlFloorNat (effQtyCeilNat remRaw.toNat (sideOi L.side M).toNat (sideRaw L.side M).toNat)
      (sideOi L.side M).toNat (sideRaw L.side M).toNat M.markPrice.toNat M.mmBps.toNat M.minMm.toNat
    MarginFieldsEq M (Market.read t m) ∧ L'.side = L.side ∧ L'.rawBasis = remRaw ∧ L'.entryK = L.entryK ∧
    L'.posPnl = L.posPnl ∧ L'.cachedMm.toNat = newMarginNat L' M M.mmBps ∧
    (M.minMm.toNat ≤ remMm → L'.cachedMm.toNat = remMm) ∧
    H'.capital.toNat + L'.lockedMm.toNat = (PortfolioHeader.read s p).capital.toNat + L.lockedMm.toNat ∧
    H'.capital.toNat + H'.totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (M.minMm.toNat ≤ remMm → remMm ≤ (PortfolioHeader.read s p).capital.toNat + L.lockedMm.toNat + L.posPnl.toNat →
      L'.cachedMm.toNat ≤ H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat ∧
      L'.cachedMm.toNat ≤ L'.lockedMm.toNat + L'.posPnl.toNat) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  have h := hRun
  unfold debitLegRaw at h
  ctx_peel h
  have hRemNe : (Leg.read s (legPtrAt p i)).rawBasis - rawSub ≠ 0 := fun e => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
    (Nat.sub_eq_zero_iff_le.mp ((MathAuto.toNat_sub_eq (Nat.le_of_lt hLt)).symm.trans (congrArg UInt64.toNat e))) hLt)
  simp only [beq_iff_eq, hRemNe, ↓reduceIte] at h
  obtain ⟨newMm, _, hNewMm, _, ctx, hLock, _⟩ :=
    syncLegMargins_spec pf hi cur _ t c.rd c.rm c.rh c.rl (room.of_sp_eq (storeU64_sp hk)) h
  have h7 := fun hMin => hNewMm.trans (newMargin_rem hSide hRemNe _ rfl hMin)
  rw [ctx.rl, ctx.rh, ctx.rm]
  dsimp only [LockFacts] at hLock ⊢
  refine ⟨MarginFieldsEq.refl _, rfl, rfl, rfl, rfl, hNewMm, h7, by omega, hLock.1, fun hMin hEq => ?_⟩
  have h7' := h7 hMin
  have := lockRebal_post_ge (Leg.read s (legPtrAt p i)).lockedMm newMm (PortfolioHeader.read s p).capital
    (PortfolioHeader.read s p).totalLockedMm (Leg.read s (legPtrAt p i)).posPnl.toNat hCapFit (by omega)
  omega
/-- `freeLegIfEmpty` is a no-op on any open leg (`side ≠ SIDE_FLAT`). -/
theorem freeLegIfEmpty_open_eq {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState}
    (hSide : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT) (h : freeLegIfEmpty p i s = .ok () t) : t = s :=
  (freeLegIfEmpty_spec pf i hi s t h).2.2.1 fun hc => hSide hc.2.1
/-- `debitFreeK` preserves `capital + totalLockedMm` and every leg's `posPnl` unconditionally (partial or full). -/
theorem debitFreeK_cap_and_pnl {d m p : Ptr} (pf : PFrame d m p) {i rawSub cur : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (room : StackRoom s 40) (h : debitFreeK m p i rawSub cur s = .ok () t) :
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → (Leg.read t (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl) := by
  obtain ⟨_, s1, h, hFree⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hClear, hNoop, hOth, hHfree, _⟩ := freeLegIfEmpty_spec pf i hi s1 t hFree
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold debitLegRaw at h
  ctx_peel h
  split at h
  all_goals
    ctx_peel h
    obtain ⟨_, _, _, _, cf, lock, _⟩ := syncLegMargins_spec pf hi cur _ s1 c.rd c.rm c.rh c.rl
      (room.of_sp_eq (by
        simp only [Leg.set_rawBasis, Leg.set_side, Market.sub_activeLegs] at *
        grind only [→ storeU8_sp, → storeU64_sp, → subU64At_sp])) h
    have hP (j : UInt64) (hj : j.toNat < 8) :
        (Leg.read s1 (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl := by
      by_cases hji : j = i
      · rw [hji, cf.rl]
      · exact congrArg Leg.posPnl (Ctx.other_leg pf hi hj (Ne.symm hji) (c.trans cf))
    refine ⟨hHfree ▸ cf.rh ▸ lock.1, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji
      refine Classical.byCases (fun hc => ?_) fun hc => hNoop hc ▸ hP j hj
      rw [hClear hc, ← hP j hj, hc.2.2.2.1]
      rfl
    · rw [hOth j hj hji, hP j hj]
end Percolator.Verify.AbstractLiqMode1Post
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1Post."
