import Percolator.Verify.AbstractOp23SettledSpMeta2

/-!
Unconditional `SpMeta` (`slot` + 8-byte `stackSp` alignment) for `Core.Kernels.tradeCore` on the
hand-off (`mode = 2` and `mode = 3`) branches.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowSpMeta

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DoStep Percolator Percolator.Core.Kernels
open Percolator.Verify.AbstractOp23SettledSpMeta Percolator.Verify.AbstractOp23SettledSpMeta2

private theorem psm_ite {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    (ha : PresSpMeta a) (hb : PresSpMeta b) : PresSpMeta (if c then a else b) :=
  PresSpMeta.ite (fun _ => ha) (fun _ => hb)

private theorem spMeta_checkOracleFresh (m cs : UInt64) : PresSpMeta (checkOracleFresh m cs) := by
  unfold checkOracleFresh
  exact PresSpMeta.bind (spMeta_loadU64 ..) fun _ =>
    PresSpMeta.bind (spMeta_loadU64 ..) fun _ => PresSpMeta.req ..

private theorem spMeta_updatePremiumEwma (m qty px markP oiRef : UInt64) :
    PresSpMeta (updatePremiumEwma m qty px markP oiRef) := by
  unfold updatePremiumEwma
  refine psm_ite (PresSpMeta.solPure _) ?_
  refine PresSpMeta.bind (spMeta_loadU64 ..) fun _ => psm_ite (PresSpMeta.solPure _) ?_
  refine PresSpMeta.bind (spMeta_loadU64 ..) fun _ => PresSpMeta.bind (spMeta_loadU64 ..) fun _ => ?_
  exact spMeta_storeU64 ..

private theorem spMeta_creditTradeFee (d m fee : UInt64) : PresSpMeta (creditTradeFee d m fee) := by
  unfold creditTradeFee
  repeat
    first
    | with_reducible apply PresSpMeta.bind
    | intro _
    | apply spMeta_addU64At
    | apply spMeta_subU64At
    | with_reducible apply PresSpMeta.pure
    | with_reducible apply PresSpMeta.solPure

private theorem spMeta_syncLeg (m p sl cs : UInt64) : PresSpMeta (syncLegMargins m p sl cs) := by
  unfold syncLegMargins activeEffQty
  repeat
    first
    | with_reducible apply PresSpMeta.bind
    | with_reducible apply psm_ite
    | intro _
    | with_reducible apply spMeta_effQtyCeil
    | with_reducible apply spMeta_computeMarginWithAdlFloor
    | with_reducible apply spMeta_checkedAdd64
    | with_reducible apply PresSpMeta.pure
    | with_reducible apply PresSpMeta.solPure
    | with_reducible apply PresSpMeta.req
    | apply spMeta_addU64At
    | apply spMeta_subU64At
    | apply spMeta_loadU8
    | apply spMeta_loadU64
    | apply spMeta_storeU8
    | apply spMeta_storeU64

private theorem spMeta_debitLeg (m p sl raw cur : UInt64) :
    PresSpMeta (debitLegRaw m p sl raw cur) := by
  unfold debitLegRaw
  repeat
    first
    | with_reducible apply PresSpMeta.bind
    | with_reducible apply psm_ite
    | intro _
    | with_reducible apply spMeta_syncLeg
    | apply spMeta_subU64At
    | with_reducible apply PresSpMeta.pure
    | with_reducible apply PresSpMeta.solPure
    | apply spMeta_loadU64
    | apply spMeta_storeU8
    | apply spMeta_storeU64

private theorem spMeta_creditLegRaw (m p slot : UInt64) (side : UInt8) (raw cur : UInt64) :
    PresSpMeta (creditLegRaw m p slot side raw cur) := by
  unfold creditLegRaw
  repeat
    first
    | with_reducible apply PresSpMeta.bind
    | with_reducible apply psm_ite
    | intro _
    | with_reducible apply spMeta_syncLeg
    | apply spMeta_addU64At
    | with_reducible apply PresSpMeta.pure
    | with_reducible apply PresSpMeta.solPure
    | apply spMeta_loadU8
    | apply spMeta_loadU64
    | apply spMeta_storeU8
    | apply spMeta_storeU64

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

private theorem spMeta_findOrAllocLegSlot (p key mid : UInt64) :
    PresSpMeta (findOrAllocLegSlot p key mid) := by
  unfold findOrAllocLegSlot
  repeat
    first
    | with_reducible apply PresSpMeta.bind
    | with_reducible apply psm_ite
    | intro _
    | with_reducible apply spMeta_findLegLoop
    | with_reducible apply spMeta_legRequireMarket_pub
    | with_reducible apply spMeta_findEmptySlotLoop
    | with_reducible apply spMeta_pubkeyCopy
    | with_reducible apply PresSpMeta.pure
    | with_reducible apply PresSpMeta.solPure
    | with_reducible apply PresSpMeta.req
    | apply spMeta_storeU8
    | apply spMeta_storeU64

/-- Unconditional `SpMeta` for `tradeCore` on the `mode = 2` and `mode = 3` branches. -/
theorem tradeCore_mode23_spMeta {d m pSell pBuy args : Ptr} {s t : SvmState}
    (hMd : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (hRun : tradeCore d m pSell pBuy args s = .ok () t) : SpMeta s t := by
  unfold tradeCore at hRun
  have hTail : ∀ (mktKey : Ptr) (mode : UInt8) (qty px fc : UInt64) (st : UInt8) (cs mid : UInt64),
      PresSpMeta (do
        SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
        if st == STATUS_ACTIVE then checkOracleFresh m cs
        let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
        let oiSide ← loadU64 m (if mode == 2 then Market.oiLongOff else Market.oiShortOff)
        let rMktSide ← loadU64 m (if mode == 2 then Market.rawBasisLongOff else Market.rawBasisShortOff)
        SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
        let slotSell ← findLegLoop pSell mid 0
        SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
        let lpSell := legPtrAt pSell slotSell
        Leg.require_market lpSell mktKey PErr.marketMismatch
        SolanaM.require ((← Leg.get_side lpSell) == targetSide) PErr.invalidSide
        let slotBuy ← findOrAllocLegSlot pBuy mktKey mid
        let lpBuy := legPtrAt pBuy slotBuy
        let sBuy ← Leg.get_side lpBuy
        SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
        let _ ← settleAndRefreshLeg d m pSell slotSell cs false
        let _ ← settleAndRefreshLeg d m pBuy slotBuy cs false
        let rSell ← Leg.get_rawBasis lpSell
        let rawXfer ← sideCapAndRedU64 oiSide rMktSide rSell qty
        let rSell' := rSell - rawXfer
        if rSell' > 0 then
          SolanaM.require ((← legCloseCap rSell' oiSide rMktSide) > 0) PErr.invalidParams
        debitLegRaw m pSell slotSell rawXfer cs
        if mode == 2 then applyExecSpread m pBuy pSell qty px
        else applyExecSpread m pSell pBuy qty px
        let markP ← Market.get_markPrice m
        let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
        if fee > 0 then
          let cBuy ← PortfolioHeader.get_capital pBuy
          SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          PortfolioHeader.set_capital pBuy (cBuy - fee)
          creditTradeFee d m fee
          updatePremiumEwma m qty px markP oiSide
        creditLegRaw m pBuy slotBuy targetSide rawXfer cs
        requirePortfolioIm pBuy fc cs
        if px != 0 && px != markP then
          let sellerPaid := (mode == 2 && px < markP) || (mode == 3 && px > markP)
          if sellerPaid then requirePortfolioIm pSell fc cs
        freeLegIfEmpty pSell slotSell) := by
    intro _ _ _ _ _ _ _ _
    repeat
      first
      | with_reducible apply PresSpMeta.bind
      | with_reducible apply psm_ite
      | intro _
      | with_reducible apply spMeta_checkOracleFresh
      | with_reducible apply spMeta_findLegLoop
      | with_reducible apply spMeta_legRequireMarket_pub
      | with_reducible apply spMeta_findOrAllocLegSlot
      | with_reducible apply spMeta_settleAndRefreshLeg_pub
      | with_reducible apply spMeta_sideCapAndRedU64_pub
      | with_reducible apply spMeta_legCloseCap
      | with_reducible apply spMeta_debitLeg
      | with_reducible apply spMeta_applyExecSpread_pub
      | with_reducible apply spMeta_computeMarginReq
      | with_reducible apply spMeta_creditTradeFee
      | with_reducible apply spMeta_updatePremiumEwma
      | with_reducible apply spMeta_creditLegRaw
      | with_reducible apply spMeta_requirePortfolioIm
      | with_reducible apply spMeta_freeLegIfEmpty
      | with_reducible apply PresSpMeta.pure
      | with_reducible apply PresSpMeta.solPure
      | with_reducible apply PresSpMeta.req
      | apply spMeta_loadU8
      | apply spMeta_loadU64
      | apply spMeta_storeU64
  obtain ⟨_, s1, h1, r1⟩ := (bind_ok_iff ..).mp hRun
  have hs1 : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨md, s2, h2, r2⟩ := (bind_ok_iff ..).mp r1
  have hmd : (md = 2 ∨ md = 3) ∧ s2 = s := by
    unfold TradeArgs.get_mode loadU8 rawLoadU8 at h2
    cases h2
    exact ⟨hMd, rfl⟩
  rcases hmd with ⟨hMdEq, rfl⟩
  obtain ⟨_, s3, h3, r3⟩ := (bind_ok_iff ..).mp r2
  obtain ⟨qty, s4, h4, r4⟩ := (bind_ok_iff ..).mp r3
  obtain ⟨px, s5, h5, r5⟩ := (bind_ok_iff ..).mp r4
  obtain ⟨fc, s6, h6, r6⟩ := (bind_ok_iff ..).mp r5
  obtain ⟨_, s7, h7, r7⟩ := (bind_ok_iff ..).mp r6
  obtain ⟨st, s8, h8, r8⟩ := (bind_ok_iff ..).mp r7
  obtain ⟨cs, s9, h9, r9⟩ := (bind_ok_iff ..).mp r8
  obtain ⟨mid, s10, h10, r10⟩ := (bind_ok_iff ..).mp r9
  have hBr : (md == 0) = false ∧ (md == 1) = false ∧ ((md == 2) || (md == 3)) = true := by
    rcases hMdEq with rfl | rfl
    · decide
    · decide
  simp only [hBr.1, hBr.2.1, hBr.2.2, Bool.false_eq_true, ↓reduceIte] at r10
  exact (((((((((spMeta_loadU8 ..).ok _ _ _ h3).trans ((spMeta_loadU64 ..).ok _ _ _ h4)).trans
    ((spMeta_loadU64 ..).ok _ _ _ h5)).trans ((spMeta_loadU64 ..).ok _ _ _ h6)).trans
    ((PresSpMeta.req ..).ok _ _ _ h7)).trans ((spMeta_loadU8 ..).ok _ _ _ h8)).trans
    (spMeta_getClockSlot.ok _ _ _ h9)).trans ((spMeta_loadU64 ..).ok _ _ _ h10)).trans
    ((hTail _ md qty px fc st cs mid).ok _ _ _ r10)

end Percolator.Verify.TypedOp23LpGrowSpMeta

#print axioms Percolator.Verify.TypedOp23LpGrowSpMeta.tradeCore_mode23_spMeta
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowSpMeta."
