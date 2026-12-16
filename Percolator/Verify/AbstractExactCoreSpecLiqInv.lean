import Percolator.Verify.AbstractExactCoreSpecLiqAlgebra
import Percolator.Verify.AbstractExactCoreSpecLiqAlgebraLeg
import Percolator.Verify.TypedResolveDebtBase
import Percolator.Verify.AbstractOiLeRawBase
import LeanSVM.Verify.Hygiene
/-!
# Invariant corollaries of the exact Liquidate / ClearDeadLeg / Resolve model (Issue #171, keystone)

Pure-algebra preservation of `OiLeRawMkt`, `FrontedDebtInv`, `LegWellFormed`, and the leg-list
`sideRaw` sum across the model functions of `AbstractExactCoreSpecLiqModel`. Combined with the
refinement theorems, these replace byte-level symbolic execution in the invariant towers.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiqInv
open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedPnlSolvent Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.AbstractOiLeRawBase
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecLiqAlgebra
open Percolator.Verify.AbstractExactCoreSpecLiqAlgebraLeg

/-- `closeSingleLegSide` preserves `OiLeRawMkt` under its exported guards. -/
theorem closeM_oiLeRawMkt (long wd : Bool) (M : Market) (rawB : UInt64) (h : OiLeRawMkt M)
    (hOk : CloseOk long wd M rawB) : OiLeRawMkt (closeM long wd M rawB) := by
  exact closeM_oiLeRaw long wd M rawB h hOk

/-- `handleClearDeadLeg` (active cap-0 dust or wind-down) preserves `OiLeRawMkt`. -/
theorem clearM_oiLeRawMkt (long wd : Bool) (M : Market) (rawB : UInt64) (h : OiLeRawMkt M)
    (hOk : CloseOk long wd M rawB) : OiLeRawMkt (clearM long wd M rawB) := by
  exact clearM_oiLeRaw long wd M rawB h hOk

/-- The active bankruptcy ADL block preserves `OiLeRawMkt`. -/
theorem adlM_oiLeRawMkt (side : UInt8) (M : Market) (rawClose : UInt64) (h : OiLeRawMkt M)
    (hOk : AdlOk side M rawClose) : OiLeRawMkt (adlM side M rawClose) := by
  exact adlM_oiLeRaw side M rawClose h hOk

/-- The `mode = 0` liquidation close and leg debit preserve `OiLeRawMkt`. -/
theorem mode0_oiLeRawMkt (side : UInt8) (M : Market) (L : Leg) (rawClose : UInt64) (h : OiLeRawMkt M)
    (hOk : if M.status = STATUS_WINDDOWN then CloseOk (side == SIDE_LONG) true M rawClose
      else AdlOk side M rawClose) : OiLeRawMkt (debitM (mode0M side M rawClose) L rawClose) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := debitM_book (mode0M side M rawClose) L rawClose
  unfold OiLeRawMkt
  rw [h1, h2, h3, h4]
  exact mode0M_oiLeRaw side M rawClose h hOk

/-- `sweepResolvedDust` preserves `OiLeRawMkt`. -/
theorem sweepQ_oiLeRawMkt (q : Dex × Market) (h : OiLeRawMkt q.2) : OiLeRawMkt (sweepQ q).2 := by
  have hb := sweepQ_book q
  have e1 : (sweepQ q).2.oiLong = q.2.oiLong := congrArg (fun t => t.1) hb
  have e2 : (sweepQ q).2.oiShort = q.2.oiShort := congrArg (fun t => t.2.1) hb
  have e3 : (sweepQ q).2.rawBasisLong = q.2.rawBasisLong := congrArg (fun t => t.2.2.1) hb
  have e4 : (sweepQ q).2.rawBasisShort = q.2.rawBasisShort := congrArg (fun t => t.2.2.2.1) hb
  unfold OiLeRawMkt
  rw [e1, e2, e3, e4]
  exact h

/-- Resolution followed by the dust sweep preserves `OiLeRawMkt`. -/
theorem resolve_oiLeRawMkt (D : Dex) (M : Market) (h : OiLeRawMkt M) :
    OiLeRawMkt (sweepQ (D, resolveM M)).2 := by
  exact sweepQ_oiLeRawMkt (D, resolveM M) h

/-- The resolved claim payout followed by the dust sweep preserves `OiLeRawMkt`. -/
theorem claim_oiLeRawMkt (D : Dex) (M : Market) (L : Leg) (h : OiLeRawMkt M) :
    OiLeRawMkt (sweepQ (claimD D M L, claimM M L)).2 := by
  exact sweepQ_oiLeRawMkt (claimD D M L, claimM M L) h

/-- `FrontedDebtInv` only reads `realizedPool`, `totalPosPnl`, `insFronted`, `kLong`, and `kShort`. -/
theorem frontedDebtInv_congr {N N' : Market} {legs : List Leg} {U : Nat}
    (h1 : N'.realizedPool = N.realizedPool) (h2 : N'.totalPosPnl = N.totalPosPnl)
    (h3 : N'.insFronted = N.insFronted) (h4 : N'.kLong = N.kLong) (h5 : N'.kShort = N.kShort) :
    FrontedDebtInv N' legs U ↔ FrontedDebtInv N legs U := by
  unfold FrontedDebtInv unrealLong unrealShort
  rw [h1, h2, h3, h4, h5]

/-- `closeSingleLegSide` leaves `FrontedDebtInv` unchanged for any leg list. -/
theorem closeM_frontedDebtInv (long wd : Bool) (M : Market) (rawB : UInt64) (legs : List Leg) (U : Nat) :
    FrontedDebtInv (closeM long wd M rawB) legs U ↔ FrontedDebtInv M legs U := by
  obtain ⟨-, h1, h3, h2, -, -, -, h4, h5, -, -⟩ := closeM_frame long wd M rawB
  exact frontedDebtInv_congr h1 h2 h3 h4 h5

/-- The `handleClearDeadLeg` market update leaves `FrontedDebtInv` unchanged for any leg list. -/
theorem clearM_frontedDebtInv (long wd : Bool) (M : Market) (rawB : UInt64) (legs : List Leg) (U : Nat) :
    FrontedDebtInv (clearM long wd M rawB) legs U ↔ FrontedDebtInv M legs U := by
  exact (frontedDebtInv_congr (N := closeM long wd M rawB) rfl rfl rfl rfl rfl).trans
    (closeM_frontedDebtInv long wd M rawB legs U)

/-- The active ADL block leaves `FrontedDebtInv` unchanged for any leg list. -/
theorem adlM_frontedDebtInv (side : UInt8) (M : Market) (rawClose : UInt64) (legs : List Leg) (U : Nat) :
    FrontedDebtInv (adlM side M rawClose) legs U ↔ FrontedDebtInv M legs U := by
  obtain ⟨h1, h3, h2, -, -, -, h4, h5⟩ := adlM_frame side M rawClose
  exact frontedDebtInv_congr h1 h2 h3 h4 h5

/-- The `mode = 0` liquidation market update leaves `FrontedDebtInv` unchanged for any leg list. -/
theorem mode0_frontedDebtInv (side : UInt8) (M : Market) (L : Leg) (rawClose : UInt64) (legs : List Leg)
    (U : Nat) : FrontedDebtInv (debitM (mode0M side M rawClose) L rawClose) legs U ↔
      FrontedDebtInv M legs U := by
  have hd : FrontedDebtInv (debitM (mode0M side M rawClose) L rawClose) legs U ↔
      FrontedDebtInv (mode0M side M rawClose) legs U := by
    unfold debitM
    split
    · exact Iff.rfl
    · exact Iff.rfl
  refine hd.trans ?_
  by_cases hw : M.status = STATUS_WINDDOWN
  · rw [mode0M, ite_eq_left hw]
    exact closeM_frontedDebtInv _ true M rawClose legs U
  · rw [mode0M, ite_eq_right hw]
    exact adlM_frontedDebtInv side M rawClose legs U

/-- Resolution only forgives fronted debt, so it preserves `FrontedDebtInv`. -/
theorem resolveM_frontedDebtInv (M : Market) (legs : List Leg) (U : Nat) (h : FrontedDebtInv M legs U) :
    FrontedDebtInv (resolveM M) legs U := by
  unfold FrontedDebtInv at h ⊢
  have hmono : ((M.totalPosPnl.toNat : Int) + ((0 : UInt64).toNat : Int)) * D ≤
      ((M.totalPosPnl.toNat : Int) + M.insFronted.toNat) * D :=
    Int.mul_le_mul_of_nonneg_right (Int.add_le_add_left (Int.ofNat_le.mpr (Nat.zero_le _)) _)
      (Int.natCast_nonneg _)
  exact Int.le_trans hmono h

/-- A leg with the model shape that kept its market key whenever it stayed active is well formed. -/
theorem legWellFormed_of_shape {pid : Pubkey} {c : TypedChainComposition.AccountDb} {L L' : Leg}
    (h : LegWellFormed pid c L) (hs : LegShape L') (hk : L'.active ≠ 0 → L.active ≠ 0 ∧ L'.market = L.market) :
    LegWellFormed pid c L' := by
  refine ⟨hs.1, hs.2, fun ha => ?_⟩
  rw [(hk ha).2]
  exact h.2.2 (hk ha).1

/-- A well-formed leg has the model shape. -/
theorem legShape_of_wellFormed {pid : Pubkey} {c : TypedChainComposition.AccountDb} {L : Leg}
    (h : LegWellFormed pid c L) : LegShape L := by
  exact ⟨h.1, h.2.1⟩

/-- The `handleClearDeadLeg` leg post-state (flatten, sync, release) is well formed. -/
theorem clear_legWellFormed {pid : Pubkey} {c : TypedChainComposition.AccountDb} (curSlot : UInt64) (M : Market)
    (H : PortfolioHeader) (L : Leg) (h : LegWellFormed pid c L) :
    LegWellFormed pid c (freeL (syncL curSlot M H (clearL L))) := by
  exact legWellFormed_of_shape h (freeL_shape _ (syncL_shape curSlot M H _ (clearL_shape L).1))
    fun ha => ⟨fun e => ha ((freeL_active _ ha).1.trans e), (freeL_active _ ha).2⟩

/-- The `mode = 0` liquidation leg post-state (debit, sync, release) is well formed. -/
theorem debit_legWellFormed {pid : Pubkey} {c : TypedChainComposition.AccountDb} (curSlot : UInt64) (M : Market)
    (H : PortfolioHeader) (L : Leg) (rawSub : UInt64) (h : LegWellFormed pid c L)
    (hLe : rawSub.toNat ≤ L.rawBasis.toNat) :
    LegWellFormed pid c (freeL (syncL curSlot M H (debitL L rawSub))) := by
  have hdm : (debitL L rawSub).active = L.active ∧ (debitL L rawSub).market = L.market := by
    unfold debitL
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  exact legWellFormed_of_shape h
    (freeL_shape _ (syncL_shape curSlot M H _ (debitL_shape L rawSub (legShape_of_wellFormed h) hLe)))
    fun ha => ⟨fun e => ha ((freeL_active _ ha).1.trans (hdm.1.trans e)), (freeL_active _ ha).2.trans hdm.2⟩

/-- The `handleClaimResolved` leg post-state is well formed. -/
theorem claim_legWellFormed {pid : Pubkey} {c : TypedChainComposition.AccountDb} (L : Leg) (h : LegWellFormed pid c L) :
    LegWellFormed pid c (claimL L) := by
  exact legWellFormed_of_shape h (claimL_shape L (legShape_of_wellFormed h)).1
    fun ha => ⟨fun e => ha ((freeL_active _ ha).1.trans e), (freeL_active _ ha).2⟩

/-- A flattened leg contributes nothing to either side's `sideRaw`. -/
theorem sideRaw_clear (side : UInt8) (curSlot : UInt64) (M : Market) (H : PortfolioHeader) (L : Leg)
    (hSide : side ≠ SIDE_FLAT) : sideRaw side [freeL (syncL curSlot M H (clearL L))] = 0 := by
  have hf : ((freeL (syncL curSlot M H (clearL L))).side == side) = false := by
    rw [(freeL_econ _).1]
    exact beq_false_of_ne (Ne.symm hSide)
  simp [sideRaw, PureChainInvariants.sumBy, hf]

/-- Exact `sideRaw` delta of the `mode = 0` leg debit on the leg's own side. -/
theorem sideRaw_debit (curSlot : UInt64) (M : Market) (H : PortfolioHeader) (L : Leg) (rawSub : UInt64)
    (hNF : L.side ≠ SIDE_FLAT) (hLe : rawSub.toNat ≤ L.rawBasis.toNat) :
    sideRaw L.side [freeL (syncL curSlot M H (debitL L rawSub))] + rawSub.toNat = sideRaw L.side [L] := by
  obtain ⟨hd, hz, hnz⟩ := debitL_raw_delta L rawSub hLe
  obtain ⟨es, er, -, -⟩ := freeL_econ (syncL curSlot M H (debitL L rawSub))
  have hR : sideRaw L.side [L] = L.rawBasis.toNat := by simp [sideRaw, PureChainInvariants.sumBy]
  rw [hR]
  by_cases e : (debitL L rawSub).rawBasis = 0
  · have hf : ((freeL (syncL curSlot M H (debitL L rawSub))).side == L.side) = false := by
      rw [es]
      exact beq_false_of_ne fun x => hNF (x.symm.trans (hz e))
    have hX : sideRaw L.side [freeL (syncL curSlot M H (debitL L rawSub))] = 0 := by
      simp [sideRaw, PureChainInvariants.sumBy, hf]
    rw [e, UInt64.toNat_zero] at hd
    rw [hX]
    exact hd
  · have ht : ((freeL (syncL curSlot M H (debitL L rawSub))).side == L.side) = true := by
      rw [es]
      exact beq_iff_eq.mpr (hnz e)
    have hX : sideRaw L.side [freeL (syncL curSlot M H (debitL L rawSub))] =
        (freeL (syncL curSlot M H (debitL L rawSub))).rawBasis.toNat := by
      simp [sideRaw, PureChainInvariants.sumBy, ht]
    rw [hX, er]
    exact hd

/-- A flattened leg contributes nothing to either side's unrealized `sideUnreal` sum. -/
theorem sideUnreal_clear (side : UInt8) (k : Nat) (curSlot : UInt64) (M : Market) (H : PortfolioHeader)
    (L : Leg) (hSide : side ≠ SIDE_FLAT) :
    sideUnreal side k [freeL (syncL curSlot M H (clearL L))] = 0 := by
  have hf : ((freeL (syncL curSlot M H (clearL L))).side == side) = false := by
    rw [(freeL_econ _).1]
    exact beq_false_of_ne (Ne.symm hSide)
  simp [sideUnreal, hf]

/-- Exact `sideUnreal` delta of the `mode = 0` leg debit on the leg's own side (entry `K` is kept). -/
theorem sideUnreal_debit (k : Nat) (curSlot : UInt64) (M : Market) (H : PortfolioHeader) (L : Leg)
    (rawSub : UInt64) (hNF : L.side ≠ SIDE_FLAT) (hLe : rawSub.toNat ≤ L.rawBasis.toNat) :
    sideUnreal L.side k [freeL (syncL curSlot M H (debitL L rawSub))] +
      (rawSub.toNat : Int) * ((L.entryK.toNat : Int) - k) = sideUnreal L.side k [L] := by
  obtain ⟨hd, hz, hnz⟩ := debitL_raw_delta L rawSub hLe
  have hEK : (debitL L rawSub).entryK = L.entryK := by
    unfold debitL
    split
    · rfl
    · rfl
  have hR : sideUnreal L.side k [L] = (L.rawBasis.toNat : Int) * ((L.entryK.toNat : Int) - k) := by
    simp [sideUnreal, legUnreal]
  rw [hR]
  by_cases e : (debitL L rawSub).rawBasis = 0
  · have hf : ((freeL (syncL curSlot M H (debitL L rawSub))).side == L.side) = false := by
      rw [(freeL_econ _).1]
      exact beq_false_of_ne fun x => hNF (x.symm.trans (hz e))
    have hX : sideUnreal L.side k [freeL (syncL curSlot M H (debitL L rawSub))] = 0 := by
      simp [sideUnreal, hf]
    rw [e, UInt64.toNat_zero] at hd
    rw [hX, ← hd, Nat.zero_add, Int.zero_add]
  · have hfree : freeL (syncL curSlot M H (debitL L rawSub)) = syncL curSlot M H (debitL L rawSub) := by
      unfold freeL
      rw [ite_eq_right fun h => e h.2.2.1]
    have ht : ((syncL curSlot M H (debitL L rawSub)).side == L.side) = true := beq_iff_eq.mpr (hnz e)
    have hEK' : (syncL curSlot M H (debitL L rawSub)).entryK = L.entryK := hEK
    have hd' : (syncL curSlot M H (debitL L rawSub)).rawBasis.toNat + rawSub.toNat = L.rawBasis.toNat := hd
    have hX : sideUnreal L.side k [syncL curSlot M H (debitL L rawSub)] =
        ((syncL curSlot M H (debitL L rawSub)).rawBasis.toNat : Int) * ((L.entryK.toNat : Int) - k) := by
      simp [sideUnreal, legUnreal, ht, hEK']
    have hc : ((syncL curSlot M H (debitL L rawSub)).rawBasis.toNat : Int) + (rawSub.toNat : Int) =
        (L.rawBasis.toNat : Int) := by
      omega
    rw [hfree, hX, ← Int.add_mul, hc]

end Percolator.Verify.AbstractExactCoreSpecLiqInv

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiqInv."
