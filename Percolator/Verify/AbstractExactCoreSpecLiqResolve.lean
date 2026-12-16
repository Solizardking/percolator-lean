import Percolator.Verify.AbstractExactCoreSpecLiqSweep
import Percolator.Verify.AbstractExactCoreSpecLiqClear
import LeanSVM.Verify.Hygiene
/-!
# Exact refinement of `handleResolveMarket` and `handleClaimResolved` tails (Issue #171, keystone)

`resolveTail` and `claimTail` are the compiled suffixes of `handleResolveMarket` (`Op 16`) and
`handleClaimResolved` (`Op 17`) after their account and status gates. Each handler factors onto its
tail by `rfl`, and each tail is pinned to its pure model (`resolveM`, `claimD` / `claimM` /
`claimH` / `claimL`) followed by the exact dust sweep `sweepQ`.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiqResolve
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.SimpleOps
open Percolator.Core.TradeAndLiqOps Percolator.TypedAccounts
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecLiqSweep
open Percolator.Verify.AbstractExactCoreSpecLiqLeg Percolator.Verify.AbstractExactCoreSpecLiqClear

/-- The `handleResolveMarket` suffix: install the resolution ratio, resolve, and sweep dust. -/
def resolveTail (dData mData : Ptr) : SolanaM Unit := do
  let rPool ← Market.get_realizedPool mData
  let totPnl ← Market.get_totalPosPnl mData
  let resNum := if rPool < totPnl then rPool else totPnl
  Market.set_resolvedNum mData resNum
  Market.set_resolvedDen mData totPnl
  Market.set_status mData STATUS_RESOLVED
  Market.set_insFronted mData 0
  sweepResolvedDust dData mData

/-- `handleResolveMarket` is its account and wind-down gates followed by `resolveTail`. -/
theorem handleResolveMarket_eq (input : Ptr) : handleResolveMarket input = (do
    let (dex, mkt, _, progId) ← Lifecycle.ResolveMarketAccs.unpack input
    checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
    checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
    let dData := AccountView.dataPtr dex
    let mData := AccountView.dataPtr mkt
    Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
    SolanaM.require ((← Market.get_status mData) == STATUS_WINDDOWN) PErr.invalidStatus
    SolanaM.require ((← Market.get_oiLong mData) == 0 && (← Market.get_oiShort mData) == 0 &&
                     (← Market.get_rawBasisLong mData) == 0 && (← Market.get_rawBasisShort mData) == 0 &&
                     (← Market.get_activeLegs mData) == 0) PErr.nonzeroOi
    resolveTail dData mData) := rfl

/-- `resolveTail` refines `resolveM` followed by `sweepQ` exactly. -/
theorem resolveTail_exact {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (h : resolveTail d m s = .ok () s') :
    Ctx s0 s' d m p lp (sweepQ (D, resolveM M)).1 (sweepQ (D, resolveM M)).2 H L := by
  unfold resolveTail at h
  ctx_peel h
  exact sweepResolvedDust_exact f c h

/-- The `handleClaimResolved` suffix: pay the resolved ratio, clear `posPnl`, release, and sweep. -/
def claimTail (dData mData fData : Ptr) (slotIdx : UInt64) : SolanaM Unit := do
  let lp := legPtrAt fData slotIdx
  let posPnl ← Leg.get_posPnl lp
  let resNum ← Market.get_resolvedNum mData
  let resDen ← Market.get_resolvedDen mData
  let pay ← if resDen == 0 || posPnl == 0 then pure 0 else mulDiv64 posPnl resNum resDen
  if pay > 0 then
    let _ ← Market.sub_realizedPool mData pay
    let _ ← Dex.sub_totalResidual dData pay
    let _ ← PortfolioHeader.add_capital fData pay
    let _ ← Dex.add_totalCapital dData pay
  if posPnl > 0 then
    let _ ← Market.sub_totalPosPnl mData posPnl
  Leg.set_posPnl lp 0
  freeLegIfEmpty fData slotIdx
  sweepResolvedDust dData mData

/-- `handleClaimResolved` is its account, status, and flat-leg gates followed by `claimTail`. -/
theorem handleClaimResolved_eq (input : Ptr) : handleClaimResolved input = (do
    let (dex, mkt, pfl, _, progId) ← DexMarketPortfolioAccs.unpack input
    checkDmp dex mkt pfl progId
    let dData := AccountView.dataPtr dex
    let mData := AccountView.dataPtr mkt
    let fData := AccountView.dataPtr pfl
    Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
    PortfolioHeader.require_dex fData (AccountView.keyPtr dex) PErr.dexMismatch
    SolanaM.require ((← Market.get_status mData) == STATUS_RESOLVED) PErr.invalidStatus
    let mid ← Market.get_marketId mData
    let slotIdx ← findLegLoop fData mid 0
    SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
    let lp := legPtrAt fData slotIdx
    Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch
    SolanaM.require ((← Leg.get_side lp) == SIDE_FLAT && (← Leg.get_rawBasis lp) == 0) PErr.nonzeroOi
    claimTail dData mData fData slotIdx) := rfl

variable {d m p : Ptr} {i : UInt64} {s0 s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}

/-- A typed-record context after a `SlotPost` is a `SlotPost` from the original state. -/
theorem SlotPost.thenCtx {D' : Dex} {M' : Market} {H' : PortfolioHeader} {L' : Leg} (pf : PFrame d m p)
    (hi : i.toNat < 8) (q : SlotPost d m p i s0 s D M H L) (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L') :
    SlotPost d m p i s0 s' D' M' H' L' :=
  ⟨c.rd, c.rm, c.rh, c.rl, fun j hj hne =>
    (Ctx.other_leg pf hi hj (Ne.symm hne) c).trans (q.others j hj hne)⟩

/-- `claimTail` refines the resolved payout, the slot release, and `sweepQ` exactly. -/
theorem claimTail_exact (pf : PFrame d m p) (hi : i.toNat < 8)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 8)
    (h : claimTail d m p i s = .ok () s') :
    SlotPost d m p i s0 s' (sweepQ (claimD D M L, claimM M L)).1 (sweepQ (claimD D M L, claimM M L)).2
      (claimH H M L) (claimL L) ∧
    (claimPay M L).toNat ≤ M.realizedPool.toNat ∧ (claimPay M L).toNat ≤ D.totalResidual.toNat ∧
    L.posPnl.toNat ≤ M.totalPosPnl.toNat := by
  have f := pf.leg hi
  unfold claimTail at h
  ctx_peel h
  rw [← TypedLiqPhases.ite_bind_solana] at h
  bdn v sP hk
  obtain ⟨rfl, hmem⟩ : v = claimPay M L ∧ MemStackOr s sP (fun _ => False) := by
    unfold claimPay
    by_cases hz : M.resolvedDen = 0 ∨ L.posPnl = 0
    · rw [ite_eq_left (by simpa only [Bool.or_eq_true, beq_iff_eq] using hz)] at hk
      obtain ⟨hv, hs⟩ := (pure_ok_iff _ _ _ _).mp hk
      rw [hv, hs]
      exact ⟨by simp only [hz, ↓reduceIte], MemStackOr.refl _ _⟩
    · rw [ite_eq_right (by simpa only [Bool.or_eq_true, beq_iff_eq] using hz)] at hk
      obtain ⟨-, hq, st⟩ := mulDiv64_step hSp hk
      exact ⟨by simpa only [hz, ↓reduceIte] using u64_eq_ofNat hq, st.2.1⟩
  have c := c.stackOnly f hmem
  by_cases hp : claimPay M L > 0
  all_goals by_cases hq : L.posPnl > 0
  all_goals
    simp only [hp, hq, ↓reduceIte] at h
    ctx_peel h
    bd
    have c : Ctx s0 _ d m p (legPtrAt p i) (claimD D M L) (claimM M L) (claimH H M L) { L with posPnl := 0 } :=
      ⟨c.rd.trans (by first | rfl | simp [claimD, u64_eq_zero_of_not_pos hp]),
        c.rm.trans (by
          first
          | rfl
          | simp [claimM, u64_eq_zero_of_not_pos hp, u64_eq_zero_of_not_pos hq]
          | simp [claimM, u64_eq_zero_of_not_pos hp]
          | simp [claimM, u64_eq_zero_of_not_pos hq]),
        c.rh.trans (by first | rfl | simp [claimH, u64_eq_zero_of_not_pos hp]), c.rl, c.w⟩
    have q := (freeLegIfEmpty_exact pf hi (SlotPost.ofCtx pf hi c) hk).1
    have c2 := sweepResolvedDust_exact f Ctx.init h
    rw [q.rd, q.rm, q.rh, q.rl] at c2
    exact ⟨SlotPost.thenCtx pf hi q c2, by first | assumption | simp [u64_eq_zero_of_not_pos hp],
      by first | assumption | simp [u64_eq_zero_of_not_pos hp],
      by first | assumption | simp [u64_eq_zero_of_not_pos hq]⟩

end Percolator.Verify.AbstractExactCoreSpecLiqResolve

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiqResolve."
