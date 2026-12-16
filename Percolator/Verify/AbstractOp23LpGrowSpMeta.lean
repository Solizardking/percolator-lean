import Percolator.Verify.AbstractOp23SettledSpMeta2

/-!
Unconditional `SpMeta` (`slot` + 8-byte `stackSp` alignment) for `Core.Kernels.tradeCore` on every
`mode` branch (the hand-off `mode = 2` and `mode = 3` branches included).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowSpMeta

open LeanSVM Percolator.Core.Kernels
open Percolator.Verify.AbstractOp23SettledSpMeta Percolator.Verify.AbstractOp23SettledSpMeta2

private theorem psm_ite {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    (ha : PresSpMeta a) (hb : PresSpMeta b) : PresSpMeta (if c then a else b) :=
  PresSpMeta.ite (fun _ => ha) (fun _ => hb)

private theorem spMeta_findEmptySlotLoop (p idx : UInt64) :
    PresSpMeta (findEmptySlotLoop p idx) := by
  rw [findEmptySlotLoop]
  by_cases h : idx ≥ MAX_LEGS
  · simp only [h, ↓reduceDIte]
    exact PresSpMeta.solPure _
  · simp only [h, ↓reduceDIte]
    have hlt : idx.toNat < 8 := by
      have hge := UInt64.not_le.mp h
      exact UInt64.lt_iff_toNat_lt.mp hge
    have _hDec : 8 - (idx + 1).toNat < 8 - idx.toNat := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    refine PresSpMeta.bind (spMeta_loadU8 ..) fun _ =>
      psm_ite (PresSpMeta.solPure _) (spMeta_findEmptySlotLoop p (idx + 1))
termination_by 8 - idx.toNat

private theorem spMeta_pubkeyCopy (dst src : UInt64) : PresSpMeta (pubkeyCopy dst src) :=
  ⟨fun _ _ _ h => by
    cases h
    exact ⟨rfl, rfl⟩⟩

set_option hygiene false in
/-- Structural `PresSpMeta` search through binds, branches and the already-proved kernels. -/
local macro "psm_auto" : tactic => `(tactic|
  repeat
    first
    | with_reducible apply PresSpMeta.bind
    | with_reducible apply psm_ite
    | intro _
    | with_reducible apply spMeta_findLegLoop
    | with_reducible apply spMeta_legRequireMarket_pub
    | with_reducible apply spMeta_findEmptySlotLoop
    | with_reducible apply spMeta_pubkeyCopy
    | with_reducible apply spMeta_updatePremiumEwma
    | with_reducible apply spMeta_creditTradeFee
    | with_reducible apply spMeta_syncLegMargins
    | with_reducible apply spMeta_debitLegRaw
    | with_reducible apply spMeta_creditLegRaw
    | with_reducible apply spMeta_findOrAllocLegSlot
    | with_reducible apply spMeta_settleAndRefreshLeg_pub
    | with_reducible apply spMeta_sideCapAndRedU64_pub
    | with_reducible apply spMeta_bilateralReduceCore_pub
    | with_reducible apply spMeta_applyExecSpread_pub
    | with_reducible apply spMeta_legCloseCap
    | with_reducible apply spMeta_effQtyCeil
    | with_reducible apply spMeta_computeMarginReq
    | with_reducible apply spMeta_computeMarginWithAdlFloor
    | with_reducible apply spMeta_checkedAdd64
    | with_reducible apply spMeta_mulDiv64
    | with_reducible apply spMeta_mulDiv64Ceil
    | with_reducible apply spMeta_requirePortfolioIm
    | with_reducible apply spMeta_freeLegIfEmpty
    | with_reducible apply spMeta_getClockSlot
    | with_reducible apply PresSpMeta.pure
    | with_reducible apply PresSpMeta.req
    | with_reducible apply PresSpMeta.fail
    | apply spMeta_addU64At
    | apply spMeta_subU64At
    | apply spMeta_loadU8
    | apply spMeta_loadU64
    | apply spMeta_storeU8
    | apply spMeta_storeU64)

private theorem spMeta_updatePremiumEwma (m qty px markP oiRef : UInt64) :
    PresSpMeta (updatePremiumEwma m qty px markP oiRef) := by
  unfold updatePremiumEwma
  psm_auto

private theorem spMeta_creditTradeFee (d m fee : UInt64) : PresSpMeta (creditTradeFee d m fee) := by
  unfold creditTradeFee
  psm_auto

private theorem spMeta_syncLegMargins (m p sl cs : UInt64) : PresSpMeta (syncLegMargins m p sl cs) := by
  unfold syncLegMargins activeEffQty
  psm_auto

private theorem spMeta_debitLegRaw (m p sl raw cur : UInt64) :
    PresSpMeta (debitLegRaw m p sl raw cur) := by
  unfold debitLegRaw
  psm_auto

private theorem spMeta_creditLegRaw (m p slot : UInt64) (side : UInt8) (raw cur : UInt64) :
    PresSpMeta (creditLegRaw m p slot side raw cur) := by
  unfold creditLegRaw
  psm_auto

private theorem spMeta_findOrAllocLegSlot (p key mid : UInt64) :
    PresSpMeta (findOrAllocLegSlot p key mid) := by
  unfold findOrAllocLegSlot
  psm_auto

/-- Unconditional `SpMeta` for `tradeCore` (every `mode` branch, the hand-off `mode = 2` and `mode = 3`
    branches included). -/
theorem spMeta_tradeCore (d m pSell pBuy args : Ptr) : PresSpMeta (tradeCore d m pSell pBuy args) := by
  unfold tradeCore checkOracleFresh postAdlRawAddU64 deriveAdlU64
  psm_auto

/-- Unconditional `SpMeta` for `tradeCore` on the `mode = 2` and `mode = 3` branches. -/
theorem tradeCore_mode23_spMeta {d m pSell pBuy args : Ptr} {s t : SvmState}
    (hMd : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (hRun : tradeCore d m pSell pBuy args s = .ok () t) : SpMeta s t :=
  hMd.elim (fun _ => (spMeta_tradeCore ..).ok _ _ _ hRun) fun _ => (spMeta_tradeCore ..).ok _ _ _ hRun

end Percolator.Verify.AbstractOp23LpGrowSpMeta

#print axioms Percolator.Verify.AbstractOp23LpGrowSpMeta.spMeta_tradeCore
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowSpMeta."
