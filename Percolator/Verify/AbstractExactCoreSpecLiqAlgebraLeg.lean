import Percolator.Verify.AbstractExactCoreSpecLiqModel
import LeanSVM.Verify.Hygiene
/-!
# Pure algebra of the exact leg, sweep, resolve, and claim model (Issue #171, keystone)

Exact deltas and frames for the leg-slot functions (`freeL`, `syncL`, `debitL`, `creditL`, `clearL`,
`claimL`), the dust sweep `sweepQ`, resolution `resolveM`, and the resolved payout `claimPay`. No
lemma here mentions an `SvmState`.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiqAlgebraLeg
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel

/-- Side and raw-basis shape of a well-formed leg: a known side, flat exactly when the basis is zero. -/
def LegShape (L : Leg) : Prop :=
  (L.side = SIDE_LONG ∨ L.side = SIDE_SHORT ∨ L.side = SIDE_FLAT) ∧ (L.side = SIDE_FLAT ↔ L.rawBasis = 0)

/-- `freeLegIfEmpty` never changes the economic fields of a leg. -/
theorem freeL_econ (L : Leg) :
    (freeL L).side = L.side ∧ (freeL L).rawBasis = L.rawBasis ∧ (freeL L).posPnl = L.posPnl ∧
    (freeL L).lockedMm = L.lockedMm := by
  unfold freeL
  split
  · rename_i h
    exact ⟨h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- A slot that is still active after `freeLegIfEmpty` kept its `active` flag and market key. -/
theorem freeL_active (L : Leg) (hAct : (freeL L).active ≠ 0) :
    (freeL L).active = L.active ∧ (freeL L).market = L.market := by
  by_cases hr : L.active ≠ 0 ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.posPnl = 0 ∧ L.lockedMm = 0
  · rw [freeL, ite_eq_left hr] at hAct
    exact absurd rfl hAct
  · rw [freeL, ite_eq_right hr]
    exact ⟨rfl, rfl⟩

/-- `freeLegIfEmpty` preserves the leg shape. -/
theorem freeL_shape (L : Leg) (h : LegShape L) : LegShape (freeL L) := by
  by_cases hr : L.active ≠ 0 ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.posPnl = 0 ∧ L.lockedMm = 0
  · rw [freeL, ite_eq_left hr]
    exact ⟨Or.inr (Or.inr rfl), fun _ => rfl, fun _ => rfl⟩
  · rw [freeL, ite_eq_right hr]
    exact h

/-- `syncLegMargins` frames the position fields of a leg. -/
theorem syncL_frame (curSlot : UInt64) (M : Market) (H : PortfolioHeader) (L : Leg) :
    (syncL curSlot M H L).side = L.side ∧ (syncL curSlot M H L).rawBasis = L.rawBasis ∧
    (syncL curSlot M H L).entryK = L.entryK ∧ (syncL curSlot M H L).posPnl = L.posPnl ∧
    (syncL curSlot M H L).active = L.active ∧ (syncL curSlot M H L).market = L.market ∧
    (syncL curSlot M H L).marketId = L.marketId := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `syncLegMargins` preserves the leg shape. -/
theorem syncL_shape (curSlot : UInt64) (M : Market) (H : PortfolioHeader) (L : Leg) (h : LegShape L) :
    LegShape (syncL curSlot M H L) := by
  exact h

/-- The leg flattened by `handleClearDeadLeg` has the flat shape. -/
theorem clearL_shape (L : Leg) : LegShape (clearL L) ∧ (clearL L).posPnl = L.posPnl ∧
    (clearL L).entryK = L.entryK ∧ (clearL L).active = L.active ∧ (clearL L).market = L.market := by
  exact ⟨⟨Or.inr (Or.inr rfl), fun _ => rfl, fun _ => rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Exact `Nat` raw-basis delta of `debitLegRaw` on the leg. -/
theorem debitL_raw_delta (L : Leg) (rawSub : UInt64) (hLe : rawSub.toNat ≤ L.rawBasis.toNat) :
    (debitL L rawSub).rawBasis.toNat + rawSub.toNat = L.rawBasis.toNat ∧
    ((debitL L rawSub).rawBasis = 0 → (debitL L rawSub).side = SIDE_FLAT) ∧
    ((debitL L rawSub).rawBasis ≠ 0 → (debitL L rawSub).side = L.side) := by
  have hd : (L.rawBasis - rawSub).toNat + rawSub.toNat = L.rawBasis.toNat := by
    rw [u64_sub_toNat hLe]
    omega
  unfold debitL
  by_cases hz : L.rawBasis - rawSub = 0
  · rw [ite_eq_left hz]
    exact ⟨hd, fun _ => rfl, fun h => absurd hz h⟩
  · rw [ite_eq_right hz]
    exact ⟨hd, fun h => absurd h hz, fun _ => rfl⟩

/-- `debitLegRaw` preserves the leg shape when it debits at most the leg's raw basis. -/
theorem debitL_shape (L : Leg) (rawSub : UInt64) (h : LegShape L) (hLe : rawSub.toNat ≤ L.rawBasis.toNat) :
    LegShape (debitL L rawSub) := by
  obtain ⟨hd, hz, hnz⟩ := debitL_raw_delta L rawSub hLe
  refine ⟨?_, ?_, hz⟩
  · by_cases e : (debitL L rawSub).rawBasis = 0
    · exact Or.inr (Or.inr (hz e))
    · rw [hnz e]
      exact h.1
  · intro hf
    apply Classical.byContradiction
    intro e
    have h0 := h.2.mp ((hnz e).symm.trans hf)
    rw [h0, UInt64.toNat_zero] at hd
    exact e (UInt64.toNat_inj.mp (Nat.eq_zero_of_add_eq_zero_right hd))

/-- `debitLegRaw` never touches the market book. -/
theorem debitM_book (M : Market) (L : Leg) (rawSub : UInt64) :
    (debitM M L rawSub).oiLong = M.oiLong ∧ (debitM M L rawSub).oiShort = M.oiShort ∧
    (debitM M L rawSub).rawBasisLong = M.rawBasisLong ∧ (debitM M L rawSub).rawBasisShort = M.rawBasisShort ∧
    (debitM M L rawSub).status = M.status := by
  unfold debitM
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `Nat` raw-basis delta of `creditLegRaw` on the leg. -/
theorem creditL_raw_delta (M : Market) (L : Leg) (side : UInt8) (rawAdd : UInt64)
    (hFit : L.rawBasis.toNat + rawAdd.toNat < 2 ^ 64) (hSide : L.side = SIDE_FLAT ∨ L.side = side) :
    (creditL M L side rawAdd).rawBasis.toNat = L.rawBasis.toNat + rawAdd.toNat ∧
    (creditL M L side rawAdd).side = side := by
  unfold creditL
  by_cases hf : L.side = SIDE_FLAT
  · rw [ite_eq_left hf]
    exact ⟨u64_add_toNat hFit, rfl⟩
  · rw [ite_eq_right hf]
    exact ⟨u64_add_toNat hFit, hSide.resolve_left hf⟩

/-- `creditLegRaw` of a positive amount on a long or short side yields a well-shaped open leg. -/
theorem creditL_shape (M : Market) (L : Leg) (side : UInt8) (rawAdd : UInt64)
    (hFit : L.rawBasis.toNat + rawAdd.toNat < 2 ^ 64) (hSide : L.side = SIDE_FLAT ∨ L.side = side)
    (hLS : side = SIDE_LONG ∨ side = SIDE_SHORT) (hPos : 0 < rawAdd.toNat) :
    LegShape (creditL M L side rawAdd) := by
  obtain ⟨hr, hs⟩ := creditL_raw_delta M L side rawAdd hFit hSide
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]
    exact hLS.elim Or.inl fun e => Or.inr (Or.inl e)
  · intro hf
    rw [hs] at hf
    exact hLS.elim (fun e => absurd (e.symm.trans hf) (by decide)) fun e => absurd (e.symm.trans hf) (by decide)
  · intro h0
    rw [h0, UInt64.toNat_zero] at hr
    exact absurd hr (by omega)

/-- The book, lifecycle, and resolution fields `sweepResolvedDust` never touches. -/
def sweepBook (q : Dex × Market) :=
  (q.2.oiLong, q.2.oiShort, q.2.rawBasisLong, q.2.rawBasisShort, q.2.status, q.2.totalPosPnl,
    q.2.resolvedNum, q.2.resolvedDen, q.2.activeLegs, q.1.totalCapital, q.1.vaultBalance)

/-- The dust stage frames `sweepBook`. -/
theorem sweepDust_book (q : Dex × Market) : sweepBook (sweepDust q) = sweepBook q := by
  unfold sweepDust
  split
  · split
    · rfl
    · rfl
  · rfl

/-- The orphan-insurance stage frames `sweepBook`. -/
theorem sweepIns_book (q : Dex × Market) : sweepBook (sweepIns q) = sweepBook q := by
  unfold sweepIns
  split
  · rfl
  · rfl

/-- The orphan-buffer stage frames `sweepBook`. -/
theorem sweepBuf_book (q : Dex × Market) : sweepBook (sweepBuf q) = sweepBook q := by
  unfold sweepBuf
  split
  · split
    · rfl
    · split
      · rfl
      · rfl
  · rfl

/-- `sweepResolvedDust` never touches the book, the lifecycle, the resolution ratio, or user capital. -/
theorem sweepQ_book (q : Dex × Market) : sweepBook (sweepQ q) = sweepBook q := by
  unfold sweepQ
  split
  · split
    · exact (sweepBuf_book _).trans ((sweepIns_book _).trans (sweepDust_book q))
    · exact sweepDust_book q
  · rfl

/-- The dust stage always leaves `realizedPool` empty. -/
theorem sweepDust_pool (q : Dex × Market) : (sweepDust q).2.realizedPool = 0 := by
  unfold sweepDust
  split
  · split
    · rfl
    · rfl
  · rename_i hn
    exact u64_eq_zero_of_not_pos hn

/-- The orphan-insurance stage keeps `realizedPool` and zeroes `insFronted`. -/
theorem sweepIns_facts (q : Dex × Market) :
    (sweepIns q).2.realizedPool = q.2.realizedPool ∧ (sweepIns q).2.insFronted = 0 := by
  unfold sweepIns
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The orphan-buffer stage keeps `realizedPool` and `insFronted`. -/
theorem sweepBuf_keep (q : Dex × Market) :
    (sweepBuf q).2.realizedPool = q.2.realizedPool ∧ (sweepBuf q).2.insFronted = q.2.insFronted := by
  unfold sweepBuf
  split
  · split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Once every claim is paid, the sweep empties `realizedPool`. -/
theorem sweepQ_pool_zero (q : Dex × Market) (hPnl : q.2.totalPosPnl = 0) : (sweepQ q).2.realizedPool = 0 := by
  unfold sweepQ
  rw [ite_eq_left hPnl]
  split
  · rw [(sweepBuf_keep _).1, (sweepIns_facts _).1]
    exact sweepDust_pool q
  · exact sweepDust_pool q

/-- On a fully claimed resolved market the sweep clears `insFronted`. -/
theorem sweepQ_resolved_fronted (q : Dex × Market) (hPnl : q.2.totalPosPnl = 0)
    (hRes : q.2.status = STATUS_RESOLVED) : (sweepQ q).2.insFronted = 0 := by
  have hs : (sweepDust q).2.status = q.2.status := congrArg (fun t => t.2.2.2.2.1) (sweepDust_book q)
  unfold sweepQ
  rw [ite_eq_left hPnl, ite_eq_left (hs.trans hRes), (sweepBuf_keep _).2]
  exact (sweepIns_facts _).2

/-- Resolution installs a ratio with `resolvedNum ≤ resolvedDen`, zero `insFronted`, and the same book. -/
theorem resolveM_facts (M : Market) :
    (resolveM M).resolvedNum.toNat ≤ (resolveM M).resolvedDen.toNat ∧ (resolveM M).insFronted = 0 ∧
    (resolveM M).status = STATUS_RESOLVED ∧ (resolveM M).realizedPool = M.realizedPool ∧
    (resolveM M).totalPosPnl = M.totalPosPnl ∧ (resolveM M).oiLong = M.oiLong ∧
    (resolveM M).oiShort = M.oiShort ∧ (resolveM M).rawBasisLong = M.rawBasisLong ∧
    (resolveM M).rawBasisShort = M.rawBasisShort := by
  exact ⟨ld_le _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A resolved payout never exceeds the leg's `posPnl` when `resolvedNum ≤ resolvedDen`. -/
theorem claimPay_le (M : Market) (L : Leg) (hRatio : M.resolvedNum.toNat ≤ M.resolvedDen.toNat) :
    (claimPay M L).toNat ≤ L.posPnl.toNat := by
  unfold claimPay
  split
  · rw [UInt64.toNat_zero]
    exact Nat.zero_le _
  · rw [UInt64.toNat_ofNat']
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_of_le_mul
      (Nat.le_trans (Nat.mul_le_mul_left _ hRatio) (Nat.le_of_eq (Nat.mul_comm _ _))))

/-- The claim payout frames the book and conserves `realizedPool + totalCapital` moves exactly. -/
theorem claim_frame (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) :
    (claimM M L).oiLong = M.oiLong ∧ (claimM M L).oiShort = M.oiShort ∧
    (claimM M L).rawBasisLong = M.rawBasisLong ∧ (claimM M L).rawBasisShort = M.rawBasisShort ∧
    (claimM M L).status = M.status ∧ (claimM M L).insFronted = M.insFronted ∧
    (claimD D M L).vaultBalance = D.vaultBalance ∧ (claimH H M L).totalLockedMm = H.totalLockedMm := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `handleClaimResolved` leaves a flat, zero-`posPnl` leg and preserves the leg shape. -/
theorem claimL_shape (L : Leg) (h : LegShape L) : LegShape (claimL L) ∧ (claimL L).posPnl = 0 := by
  exact ⟨freeL_shape _ h, (freeL_econ _).2.2.1⟩

end Percolator.Verify.AbstractExactCoreSpecLiqAlgebraLeg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiqAlgebraLeg."
