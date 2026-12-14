import Percolator.Verify.TypedOp23SettledSpMeta2

/-!
Unconditional `SpMeta` (`slot` + 8-byte `stackSp` alignment) for `Core.Kernels.tradeCore` on the
reducing-close (`mode = 1`) branch.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledCoreSpMeta

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DoStep Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedOp23SettledSpMeta Percolator.Verify.TypedOp23SettledSpMeta2

private theorem psm_ite {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    (ha : PresSpMeta a) (hb : PresSpMeta b) : PresSpMeta (if c then a else b) :=
  PresSpMeta.ite (fun _ => ha) (fun _ => hb)

/-- Unconditional `SpMeta` for `tradeCore` on the `mode = 1` branch. -/
theorem tradeCore_mode1_spMeta {d m pL pS args : Ptr} {s t : SvmState}
    (hMd : s.readU8 (args + TradeArgs.modeOff) = 1)
    (hRun : tradeCore d m pL pS args s = .ok () t) : SpMeta s t := by
  unfold tradeCore at hRun
  have hTail : ∀ (mktKey : Ptr) (aw : UInt8) (qty px fc : UInt64) (st : UInt8) (cs mid : UInt64),
      PresSpMeta (do
        SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
        let slotL ← findLegLoop pL mid 0
        let slotS ← findLegLoop pS mid 0
        SolanaM.require (slotL < MAX_LEGS && slotS < MAX_LEGS) PErr.legNotFound
        let lpL := legPtrAt pL slotL
        let lpS := legPtrAt pS slotS
        Leg.require_market lpL mktKey PErr.marketMismatch
        Leg.require_market lpS mktKey PErr.marketMismatch
        SolanaM.require ((← Leg.get_side lpL) == SIDE_LONG && (← Leg.get_side lpS) == SIDE_SHORT) PErr.invalidSide
        let _ ← settleAndRefreshLeg d m pL slotL cs false
        let _ ← settleAndRefreshLeg d m pS slotS cs false
        let oiL ← Market.get_oiLong m
        let oiS ← Market.get_oiShort m
        let rLegL ← Leg.get_rawBasis lpL
        let rLegS ← Leg.get_rawBasis lpS
        let rMktL ← Market.get_rawBasisLong m
        let rMktS ← Market.get_rawBasisShort m
        let redL ← sideCapAndRedU64 oiL rMktL rLegL qty
        let redS ← sideCapAndRedU64 oiS rMktS rLegS qty
        bilateralReduceCore m pL pS slotL slotS qty redL redS cs true
        applyExecSpread m pS pL qty px (aw == 0)
        let markP ← Market.get_markPrice m
        if px != 0 && px != markP then
          if px > markP then requirePortfolioIm pS fc cs else requirePortfolioIm pL fc cs
        freeLegIfEmpty pL slotL
        freeLegIfEmpty pS slotS) := by
    intro _ _ _ _ _ _ _ _
    repeat
      first
      | with_reducible apply PresSpMeta.bind
      | with_reducible apply psm_ite
      | intro _
      | with_reducible apply spMeta_findLegLoop
      | with_reducible apply spMeta_legRequireMarket_pub
      | with_reducible apply spMeta_settleAndRefreshLeg_pub
      | with_reducible apply spMeta_sideCapAndRedU64_pub
      | with_reducible apply spMeta_bilateralReduceCore_pub
      | with_reducible apply spMeta_applyExecSpread_pub
      | with_reducible apply spMeta_requirePortfolioIm
      | with_reducible apply spMeta_freeLegIfEmpty
      | with_reducible apply PresSpMeta.pure
      | with_reducible apply PresSpMeta.solPure
      | with_reducible apply PresSpMeta.req
      | apply spMeta_loadU8
      | apply spMeta_loadU64
  obtain ⟨_, s1, h1, r1⟩ := (bind_ok_iff ..).mp hRun
  have hs1 : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨md, s2, h2, r2⟩ := (bind_ok_iff ..).mp r1
  have hmd : md = 1 ∧ s2 = s := by
    unfold TradeArgs.get_mode loadU8 rawLoadU8 at h2
    cases h2
    exact ⟨hMd, rfl⟩
  rcases hmd with ⟨rfl, rfl⟩
  obtain ⟨aw, s3, h3, r3⟩ := (bind_ok_iff ..).mp r2
  obtain ⟨qty, s4, h4, r4⟩ := (bind_ok_iff ..).mp r3
  obtain ⟨px, s5, h5, r5⟩ := (bind_ok_iff ..).mp r4
  obtain ⟨fc, s6, h6, r6⟩ := (bind_ok_iff ..).mp r5
  obtain ⟨_, s7, h7, r7⟩ := (bind_ok_iff ..).mp r6
  obtain ⟨st, s8, h8, r8⟩ := (bind_ok_iff ..).mp r7
  obtain ⟨cs, s9, h9, r9⟩ := (bind_ok_iff ..).mp r8
  obtain ⟨mid, s10, h10, r10⟩ := (bind_ok_iff ..).mp r9
  simp only [show ((1 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((1 : UInt8) == 1) = true from rfl] at r10
  exact (((((((((spMeta_loadU8 ..).ok _ _ _ h3).trans ((spMeta_loadU64 ..).ok _ _ _ h4)).trans
    ((spMeta_loadU64 ..).ok _ _ _ h5)).trans ((spMeta_loadU64 ..).ok _ _ _ h6)).trans
    ((PresSpMeta.req ..).ok _ _ _ h7)).trans ((spMeta_loadU8 ..).ok _ _ _ h8)).trans
    (spMeta_getClockSlot.ok _ _ _ h9)).trans ((spMeta_loadU64 ..).ok _ _ _ h10)).trans
    ((hTail _ aw qty px fc st cs mid).ok _ _ _ r10)

end Percolator.Verify.TypedOp23SettledCoreSpMeta

#print axioms Percolator.Verify.TypedOp23SettledCoreSpMeta.tradeCore_mode1_spMeta
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledCoreSpMeta."
