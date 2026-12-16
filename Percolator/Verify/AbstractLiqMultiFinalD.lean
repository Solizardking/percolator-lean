import Percolator.Verify.AbstractLiqMultiFinalC
namespace Percolator.Verify.AbstractLiqMultiFinalD
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  TypedGeneralLiveness AbstractLiqMode1ExistsA AbstractLiqMode1ExistsB AbstractLiqMode1HelpersA
  AbstractLiqMode1HelpersB
/-- Account and arithmetic resources for the takeover after settlement and the fee transfer.
All reads are based at the actual post-fee state, including positive-fee SPL writes. -/
structure TakeoverResources (s : SvmState) where
  (dex mkt victim tokProg kp ko : AccountView) (pid : Ptr) (nAcc : UInt64) (freshCtx : Ptr)
  (ctxNonzero : freshCtx ≠ 0) (i k slot : UInt64) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
  (HK : PortfolioHeader) (LK : Leg)
  frame : AbstractTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr victim) (AccountView.dataPtr kp)
  (idx : i.toNat < 8) (kidx : k.toNat < 8)
  reads : Ctx s s (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  kreads : Ctx s s (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
    (legPtrAt (AccountView.dataPtr kp) k) D M HK LK
  (room : StackRoom s 1000) (nine : decide (nAcc ≥ 9) = true)
  cursors : AccountView.nextCursor tokProg s = .ok kp s ∧ AccountView.nextCursor kp s = .ok ko s
  guards : AbstractLiqMode1Base.TakerGuards dex victim kp ko pid s
  marketKey : ∀ u, MemStackOr s u (AbstractTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey u (AccountView.keyPtr mkt) = L.market
  keyValid : SpanValid (AccountView.keyPtr mkt) 32
  keyDisj : spansDisjoint (AccountView.keyPtr mkt) 32 (AccountView.dataPtr kp) PflOff.size
  (active : L.active ≠ 0) (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat) (pnl : L.posPnl = 0)
  (lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (capFit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
  (mmLe : L.cachedMm.toNat ≤ H.totalMm.toNat) (mmPos : 0 < L.cachedMm.toNat)
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  kfree : LK.active = 0
  kocc : ∀ j : UInt64, j.toNat < k.toNat → (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).active ≠ 0
  kmiss : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).marketId ≠ M.marketId
  kother : ∀ j : UInt64, j.toNat < 8 → j ≠ k → (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read s (legPtrAt (AccountView.dataPtr kp) j)).side = SIDE_FLAT
  (kmm : HK.totalMm.toNat + M.minMm.toNat < 2 ^ 64) (kim : HK.totalIm.toNat + M.minMm.toNat < 2 ^ 64)
  (kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64) (kcnt : M.activeLegs.toNat + 1 < 2 ^ 64)
  kfits : SyncFits (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis) (bumped M) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat
  (mktArr : Ptr) (ctxLow : s.stackSp.toNat ≤ freshCtx.toNat) (ctxHigh : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat)
  (arrLow : s.stackSp.toNat ≤ mktArr.toNat) (arrHigh : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat)
  (ctxPid : s.readU64 freshCtx = pid) (ctxArray : s.readU64 (freshCtx + 8) = mktArr)
  (ctxLength : s.readU64 (freshCtx + 16) = 1) (ctxHead : s.readU64 mktArr = mkt) (nonzero : mkt ≠ 0)
  (magic : M.magic = MAGIC_MARKET)
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  pubkeys : ∀ u, MemStackOr s u (AbstractTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
    u.readU64 (mkt + ABI.accDataLenOffset) = Market.size
abbrev TakeoverResources.d {s : SvmState} (h : TakeoverResources s) := AccountView.dataPtr h.dex
abbrev TakeoverResources.m {s : SvmState} (h : TakeoverResources s) := AccountView.dataPtr h.mkt
abbrev TakeoverResources.pT {s : SvmState} (h : TakeoverResources s) := AccountView.dataPtr h.victim
abbrev TakeoverResources.pK {s : SvmState} (h : TakeoverResources s) := AccountView.dataPtr h.kp
end Percolator.Verify.AbstractLiqMultiFinalD
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiFinalD."
