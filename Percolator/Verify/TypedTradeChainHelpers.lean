import Percolator.Verify.TypedLiveWinnerRealize
import Percolator.Verify.AbstractLiqMode1HelpersB
import Percolator.Verify.TypedReduceOnlyMultiLegDispatch
import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.Hygiene

/-!
Shared instruction codecs and kernel-step lemmas (`findOrAllocLegSlot_empty0_exists`,
`requirePortfolioIm_slot0_exists`) for constructive compiled `Core.dispatch` Op 11 (`Trade`).
-/

namespace Percolator.Verify.TypedTradeChainHelpers

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedLiqForwardHelpers Percolator.Verify.AbstractLiqMode1HelpersA
  Percolator.Verify.AbstractLiqMode1HelpersB
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedOutageExit

/-- Canonical 18-byte Op 11 (`Trade`) instruction: `[11, mode, qty:u64, execPrice:u64]`. -/
def tradeIx (mode : UInt8) (qty execPrice : UInt64) : ByteArray :=
  ⟨#[IxOp.trade, mode,
    qty.toUInt8, (qty >>> 8).toUInt8, (qty >>> 16).toUInt8, (qty >>> 24).toUInt8,
    (qty >>> 32).toUInt8, (qty >>> 40).toUInt8, (qty >>> 48).toUInt8, (qty >>> 56).toUInt8,
    execPrice.toUInt8, (execPrice >>> 8).toUInt8, (execPrice >>> 16).toUInt8, (execPrice >>> 24).toUInt8,
    (execPrice >>> 32).toUInt8, (execPrice >>> 40).toUInt8, (execPrice >>> 48).toUInt8,
    (execPrice >>> 56).toUInt8]⟩

@[simp] theorem tradeIx_size (mode : UInt8) (qty execPrice : UInt64) : (tradeIx mode qty execPrice).size = 18 := rfl
@[simp] theorem tradeIx_op (mode : UInt8) (qty execPrice : UInt64) :
    byteArrayRead (tradeIx mode qty execPrice) 0 = IxOp.trade := rfl
@[simp] theorem tradeIx_mode (mode : UInt8) (qty execPrice : UInt64) :
    byteArrayRead (tradeIx mode qty execPrice) 1 = mode := rfl
@[simp] theorem tradeIx_qty (mode : UInt8) (qty execPrice : UInt64) :
    byteArrayReadU64 (tradeIx mode qty execPrice) 2 = qty := withdrawIx_amount qty
@[simp] theorem tradeIx_execPrice (mode : UInt8) (qty execPrice : UInt64) :
    byteArrayReadU64 (tradeIx mode qty execPrice) 10 = execPrice := withdrawIx_amount execPrice

/-- Canonical 6-account Op 11 (`Trade`) metadata list `[dex, mkt, pflL, ownerL, pflS, ownerS]`. -/
def tradeMetas (dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflLKey, true⟩, ⟨ownerLKey, false⟩,
   ⟨pflSKey, true⟩, ⟨ownerSKey, false⟩]

/-- Expected margin (`newMarginNat`) for a balanced leg (`oi = rawBasis = qty`). -/
def balMarginNat (qty markPrice bps minMm : UInt64) : Nat :=
  let notCeil := (qty.toNat * markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat
  let req := (notCeil * bps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
  if req < minMm.toNat then minMm.toNat else req

/-- Newly allocated flat leg record written to slot 0 by `findOrAllocLegSlot`. -/
def allocFlatLeg (mid : UInt64) (mktKey : Pubkey) : Leg :=
  { active := 1, side := SIDE_FLAT, bankruptMark := 0, postOracle := 0,
    marketId := mid, market := mktKey, rawBasis := 0, entryK := K_ZERO,
    posPnl := 0, cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }

/-- On a portfolio whose 8 legs are all `zeroLeg` (inactive), `findOrAllocLegSlot` allocates
slot 0 with `allocFlatLeg mid (readPubkey s mktKeyPtr)`. -/
theorem findOrAllocLegSlot_empty0_exists {d m p : Ptr} (pf : PFrame d m p)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H zeroLeg)
    (hAll : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0)
    (mktKeyPtr : Ptr) (hMkSpan : SpanValid mktKeyPtr 32)
    (hMkDisj : spansDisjoint mktKeyPtr 32 p PflOff.size) (mid : UInt64) :
    ∃ t, findOrAllocLegSlot p mktKeyPtr mid s = .ok 0 t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p (legPtrAt p 0) D M H (allocFlatLeg mid (readPubkey s mktKeyPtr)) := by
  obtain ⟨t, hRun, cOut, hSp⟩ := findOrAllocLegSlot_alloc_exists pf (k := 0) (by decide) c
    mktKeyPtr mid hMkSpan hMkDisj (fun j hj => Or.inl (hAll j hj)) (fun _ h => absurd h (Nat.not_lt_zero _)) rfl
  exact ⟨t, hRun, hSp, cOut⟩

/-- `requirePortfolioIm` succeeds on a single-leg portfolio whose slot 0 is a fresh, locked
open leg matching `mktArr[0] = mkt` and whose slots 1..7 are inactive (`active = 0`). -/
theorem requirePortfolioIm_slot0_exists {p freshCtx curSlot : Ptr} {s : SvmState}
    (vp : SpanValid p PflOff.size) (hCtxNz : freshCtx ≠ 0) (room : StackRoom s 80)
    (h0Fresh : (Leg.read s (legPtrAt p 0)).lastRefreshSlot = curSlot)
    (h0Bk : (Leg.read s (legPtrAt p 0)).bankruptMark = 0)
    (h0Lock : (Leg.read s (legPtrAt p 0)).cachedMm ≤ (Leg.read s (legPtrAt p 0)).lockedMm)
    (hRest : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → (Leg.read s (legPtrAt p j)).active = 0)
    (hSup : SuppliedLiveLeg p (legPtrAt p 0) freshCtx curSlot s)
    (hImEq : (Leg.read s (legPtrAt p 0)).cachedIm.toNat =
      newMarginNat (Leg.read s (legPtrAt p 0))
        (Market.read s (AccountView.dataPtr hSup.market))
        (Market.read s (AccountView.dataPtr hSup.market)).imBps)
    (hCapFit : (PortfolioHeader.read s p).capital.toNat +
      (PortfolioHeader.read s p).totalLockedMm.toNat < 2 ^ 64)
    (hImOk : (PortfolioHeader.read s p).totalIm.toNat ≤
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat) :
    ∃ t, requirePortfolioIm p freshCtx curSlot s = .ok () t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 40 := by
  let P (n : Nat) (t : SvmState) := MemStackOr s t (fun _ => False) ∧ StackStep s t 40 ∧
    (n = 0 → t = s)
  obtain ⟨t, hLoop, hMem, hSt, _⟩ := checkAllLegsFreshLoop_locked_compose p freshCtx curSlot 0 s P
    ⟨MemStackOr.refl s _, StackStep.refl s _, fun _ => rfl⟩ hCtxNz
    (fun j t _ hj ⟨hm, hst, h0⟩ => ⟨hm, hst, fun h => absurd h (Nat.succ_ne_zero _)⟩)
    (fun j t _ hj ⟨hm, _, h0⟩ ha _ => by
      by_cases hj0 : j = 0
      · subst hj0
        rw [h0 rfl]
        exact h0Fresh
      · have hEq := leg_read_of_frame vp hj hm
        exact absurd ((congrArg Leg.active hEq).trans (hRest j hj hj0)) ha)
    (fun j t _ hj ⟨hm, _, h0⟩ ha _ => by
      by_cases hj0 : j = 0
      · subst hj0
        rw [h0 rfl]
        exact ⟨h0Bk, h0Lock⟩
      · have hEq := leg_read_of_frame vp hj hm
        exact absurd ((congrArg Leg.active hEq).trans (hRest j hj hj0)) ha)
    (fun j t _ hj ⟨hm, _, h0⟩ ha _ => by
      by_cases hj0 : j = 0
      · subst hj0
        rw [h0 rfl]
        obtain ⟨u, hV, hStep⟩ := verifyLegMktFresh_locked_exists hSup (room.mono (by omega)) hImEq
        exact ⟨u, hV, hStep.2.1, hStep.1, fun h => absurd h (Nat.succ_ne_zero _)⟩
      · have hEq := leg_read_of_frame vp hj hm
        exact absurd ((congrArg Leg.active hEq).trans (hRest j hj hj0)) ha)
  have rh := PortfolioHeader.read_eq_of_memStackOr (vp.mono (by decide)) hMem (by simp)
  refine ⟨t, ?_, hMem, hSt⟩
  unfold requirePortfolioIm
  refine bind_step hLoop (bind_step (fieldRun PortfolioHeader.capital rh)
    (bind_step (fieldRun PortfolioHeader.totalLockedMm rh)
      (bind_step (checkedAdd64_succeeds _ _ t hCapFit)
        (bind_step (fieldRun PortfolioHeader.totalIm rh) (guard ?_)))))
  simpa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt hCapFit] using hImOk

#print axioms findOrAllocLegSlot_empty0_exists
#print axioms requirePortfolioIm_slot0_exists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeChainHelpers."

end Percolator.Verify.TypedTradeChainHelpers
