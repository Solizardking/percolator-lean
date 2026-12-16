import Percolator.Verify.AbstractExactCoreSpecTradeFee
import Percolator.Verify.AbstractExactCoreSpecTradeBilat
import Percolator.Verify.TypedCoreLiveOpsDischarge
import Percolator.Verify.AbstractCensorshipBounds

/-!
# Exact record-level spec for the `tradeCore` hand-off tail (modes 2 and 3)

`handoffTail` is the compiled code of `tradeCore` modes 2 / 3 after the two `settleAndRefreshLeg` calls
and up to (not including) the final `freeLegIfEmpty`. `handoffModel` is its pure `TradeState` post-state
(seller = long-slot portfolio, buyer = short-slot portfolio), parametric in the transferred raw basis,
and `handoffTail_exact` is the refinement theorem.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeHandoff

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.TypedCoreLiveOpsDischarge.FinancialTrade (sideCap_rule)
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradePrims
open Percolator.Verify.AbstractExactCoreSpecTradeFee
open Percolator.Verify.AbstractExactCoreSpecTradeBilat (capCheck_skip)

/-- `tradeCore` modes 2 / 3 after both settles, up to the final `freeLegIfEmpty` (verbatim kernel code). -/
def handoffTail (dData mData fLData fSData : Ptr) (mode : UInt8)
    (slotSell slotBuy qty execPrice freshCtx curSlot oiSide rMktSide : UInt64) : SolanaM Unit := do
  let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
  let lpSell := legPtrAt fLData slotSell
  let rSell ← Leg.get_rawBasis lpSell
  let rawXfer ← sideCapAndRedU64 oiSide rMktSide rSell qty
  let rSell' := rSell - rawXfer
  if rSell' > 0 then
    SolanaM.require ((← legCloseCap rSell' oiSide rMktSide) > 0) PErr.invalidParams
  debitLegRaw mData fLData slotSell rawXfer curSlot
  if mode == 2 then
    applyExecSpread mData fSData fLData qty execPrice
  else
    applyExecSpread mData fLData fSData qty execPrice
  let markP ← Market.get_markPrice mData
  let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps mData)
  if fee > 0 then
    let cBuy ← PortfolioHeader.get_capital fSData
    SolanaM.require (cBuy >= fee) PErr.insufficientFunds
    PortfolioHeader.set_capital fSData (cBuy - fee)
    creditTradeFee dData mData fee
    updatePremiumEwma mData qty execPrice markP oiSide
  creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
  requirePortfolioIm fSData freshCtx curSlot
  if execPrice != 0 && execPrice != markP then
    let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
    if sellerPaid then
      requirePortfolioIm fLData freshCtx curSlot
  freeLegIfEmpty fLData slotSell

/-- Exec spread of a hand-off on post-debit records `T` (the buyer pays above the mark in mode 2). -/
def handoffPaid (T : TradeState) (mode : UInt8) (qty px : UInt64) : TradeState :=
  if mode == 2 then (spreadModel T.swap qty px).swap else spreadModel T qty px

/-- Buyer trade fee of a hand-off, computed on the post-spread market. -/
def handoffFee (T : TradeState) (mode : UInt8) (qty px cur x : UInt64) : UInt64 :=
  feeVal (handoffPaid (debitL T x cur) mode qty px).mkt qty

/-- Records after the seller debit, the exec spread and the buyer fee of a hand-off. -/
def handoffFeed (T : TradeState) (mode : UInt8) (qty px cur oiSide x : UInt64) : TradeState :=
  feeBuyer (handoffPaid (debitL T x cur) mode qty px) (handoffFee T mode qty px cur x) qty px oiSide

/-- Pure post-state of `handoffTail`: seller debit, exec spread, buyer fee, buyer credit. -/
def handoffModel (T : TradeState) (mode : UInt8) (qty px cur oiSide x : UInt64) : TradeState :=
  creditS (handoffFeed T mode qty px cur oiSide x) (if mode == 2 then SIDE_LONG else SIDE_SHORT) x cur

/-- Solvency facts of the mode-directed exec spread of a hand-off. -/
def HandoffSpreadOk (T : TradeState) (mode : UInt8) (qty px : UInt64) : Prop :=
  if mode == 2 then SpreadOk T.swap qty px else SpreadOk T qty px

/-- Everything a successful `handoffTail` run establishes on the post-settle records. -/
structure HandoffOk (T : TradeState) (mode : UInt8) (qty px cur oiSide x : UInt64) : Prop where
  debit : DebitOk T.mkt T.hdrL T.legL x
  spread : HandoffSpreadOk (debitL T x cur) mode qty px
  feeNat : (handoffFee T mode qty px cur x).toNat = marginReqNat qty.toNat
    (handoffPaid (debitL T x cur) mode qty px).mkt.markPrice.toNat
    (handoffPaid (debitL T x cur) mode qty px).mkt.tradeFeeBps.toNat
  fee : handoffFee T mode qty px cur x > 0 →
    handoffFee T mode qty px cur x ≤ (handoffPaid (debitL T x cur) mode qty px).hdrS.capital ∧
    FeeOk (handoffPaid (debitL T x cur) mode qty px).dex (handoffPaid (debitL T x cur) mode qty px).mkt
      (handoffFee T mode qty px cur x)
  credit : CreditOk (handoffFeed T mode qty px cur oiSide x).mkt (handoffFeed T mode qty px cur oiSide x).hdrS
    (handoffFeed T mode qty px cur oiSide x).legS (if mode == 2 then SIDE_LONG else SIDE_SHORT) x

/-- Exact rule for the mode-directed exec spread of the hand-off. -/
theorem handoffSpread_rule {α : Type} {k : SolanaM α} {a : α} {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {iL iS : UInt64} (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {mode : UInt8} {qty px : UInt64}
    {s t : SvmState} {T : TradeState} (r : Reads s d m pL pS iL iS T) (room : StackRoom s 16)
    (h : (if (mode == 2) = true then (do
        applyExecSpread m pS pL qty px
        k) else (do
        applyExecSpread m pL pS qty px
        k)) s = .ok a t) :
    ∃ u, Reads u d m pL pS iL iS (handoffPaid T mode qty px) ∧ StackStep s u 16 ∧
      OtherLegs s u pL iL ∧ OtherLegs s u pS iS ∧ HandoffSpreadOk T mode qty px ∧ k u = .ok a t := by
  split at h
  next hm =>
    bdn _ u hk
    obtain ⟨ru, st, oS, oL, ok⟩ := applyExecSpread_exact qf.swap hiS hiL r.swap room hk
    refine ⟨u, ?_, st, oL, oS, ?_, h⟩
    · simp only [handoffPaid, hm, ↓reduceIte]
      exact ru.swap
    · simp only [HandoffSpreadOk, hm, ↓reduceIte]
      exact ok
  next hm =>
    bdn _ u hk
    obtain ⟨ru, st, oL, oS, ok⟩ := applyExecSpread_exact qf hiL hiS r room hk
    refine ⟨u, ?_, st, oL, oS, ?_, h⟩
    · simp only [handoffPaid, hm]
      exact ru
    · simp only [HandoffSpreadOk, hm]
      exact ok

/-- The optional seller `requirePortfolioIm` only touches the stack. -/
theorem optIm_skip {α : Type} {c : Bool} {p fc cur : UInt64} {k : SolanaM α} {a : α}
    {s t : SvmState} (room : StackRoom s 320)
    (h : (if c = true then (do
        requirePortfolioIm p fc cur
        k) else k) s = .ok a t) :
    ∃ u, MemStackOr s u (fun _ => False) ∧ StackStep s u 320 ∧ k u = .ok a t := by
  split at h
  · bdn _ u hk
    obtain ⟨mem, st⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack _ _ _ room hk
    exact ⟨u, mem, st, h⟩
  · exact ⟨s, MemStackOr.refl _ _, StackStep.refl _ _, h⟩

/-- Exact refinement of the `tradeCore` hand-off tail (modes 2 / 3): from the successful run alone, the
    six records read as `handoffModel` at the transferred raw basis `sideCapAndRedU64` returned,
    `HandoffOk` holds, and only the final `freeLegIfEmpty` on the seller slot remains. -/
theorem handoffTail_exact {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {iL iS : UInt64}
    (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {mode : UInt8} {qty px fc cur oiSide rMktSide : UInt64}
    {s t : SvmState} {T : TradeState} (r : Reads s d m pL pS iL iS T) (room : StackRoom s 776)
    (h : handoffTail d m pL pS mode iL iS qty px fc cur oiSide rMktSide s = .ok () t) :
    ∃ rawXfer s1 u, sideCapAndRedU64 oiSide rMktSide T.legL.rawBasis qty s = .ok rawXfer s1 ∧
      SideCapOk oiSide rMktSide T.legL.rawBasis qty rawXfer ∧
      Reads u d m pL pS iL iS (handoffModel T mode qty px cur oiSide rawXfer) ∧ StackStep s u 776 ∧
      OtherLegs s u pL iL ∧ OtherLegs s u pS iS ∧ HandoffOk T mode qty px cur oiSide rawXfer ∧
      freeLegIfEmpty pL iL u = .ok () t := by
  unfold handoffTail at h
  dsimp only at h
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  rw [r.legL] at h
  bdn rawXfer s1 hx
  obtain ⟨fx, st1⟩ := sideCap_rule (Nat.le_trans (by decide) room.1) room.2 hx
  have m1 := fx.to_memStackOr room.2
  have r1 := r.stackOnly qf hiL hiS m1
  obtain ⟨s2, m2, st2, h⟩ := capCheck_skip (StackStep.room_after (need := 8) (room.mono (by omega)) st1) h
  have r2 := r1.stackOnly qf hiL hiS m2
  have stB := st1.trans st2
  bdn _ s3 hd
  obtain ⟨c3, st3, ok3⟩ := debitLegRaw_exact qf.pfL hiL r2.ctxL
    (StackStep.room_after (need := 40) (room.mono (by omega)) stB) hd
  obtain ⟨r3, oL3, oS3⟩ := r2.stepL qf hiL hiS c3
  have r3' : Reads s3 d m pL pS iL iS (debitL T rawXfer cur) := r3
  have stC := stB.trans st3
  obtain ⟨s4, r4, st4, oL4, oS4, ok4, h⟩ := handoffSpread_rule qf hiL hiS r3'
    (StackStep.room_after (need := 16) (room.mono (by omega)) stC) h
  have stD := stC.trans st4
  replace h := HandlerStepAuto.step_get (Market.get_markPrice_ok_iff _) h
  rw [r4.mkt] at h
  replace h := HandlerStepAuto.step_get (Market.get_tradeFeeBps_ok_iff _) h
  rw [r4.mkt] at h
  bdn fee s5 hfee
  obtain ⟨vfee, st5, m5, -⟩ := computeMarginReq_spec
    (StackStep.room_after (need := 16) (room.mono (by omega)) stD) hfee
  have efee : fee = feeVal (handoffPaid (debitL T rawXfer cur) mode qty px).mkt qty := word_eq_ofNat vfee
  subst efee
  have r5 := r4.stackOnly qf hiL hiS m5
  have stE := stD.trans st5
  obtain ⟨s6, r6, sp6, oL6, oS6, ok6, h⟩ := feeBuyer_rule qf hiL hiS r5 rfl h
  have stF : StackStep s s6 (16 + 8 + 40 + 16 + 16) := by
    unfold StackStep at stE ⊢
    rw [sp6]
    exact stE
  bdn _ s7 hc
  obtain ⟨c7, st7, ok7⟩ := creditLegRaw_exact qf.pfS hiS r6.ctxS
    (StackStep.room_after (need := 40) (room.mono (by omega)) stF) hc
  obtain ⟨r7, oL7, oS7⟩ := r6.stepS qf hiL hiS c7
  have stG := stF.trans st7
  bdn _ s8 hi1
  obtain ⟨m8, st8⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack _ _ _
    (StackStep.room_after (need := 320) (room.mono (by omega)) stG) hi1
  have r8 := r7.stackOnly qf hiL hiS m8
  have stH := stG.trans st8
  obtain ⟨s9, m9, st9, h⟩ : ∃ s9, MemStackOr s8 s9 (fun _ => False) ∧ StackStep s8 s9 320 ∧
      freeLegIfEmpty pL iL s9 = .ok () t := by
    split at h
    · exact optIm_skip (StackStep.room_after (need := 320) (room.mono (by omega)) stH) h
    · exact ⟨s8, MemStackOr.refl _ _, StackStep.refl _ _, h⟩
  have r9 := r8.stackOnly qf hiL hiS m9
  have fL := qf.pfL
  have fS := qf.pfS
  have bnd := AbstractCensorshipBounds.sideCapAndRedU64_spec (room.mono (by omega)) hx
  exact ⟨rawXfer, s1, s9, hx, bnd, r9, (stH.trans st9).mono (by omega),
    (OtherLegs.of_stack fL iL m1).trans ((OtherLegs.of_stack fL iL m2).trans (oL3.trans (oL4.trans
      ((OtherLegs.of_stack fL iL m5).trans (oL6.trans (oL7.trans ((OtherLegs.of_stack fL iL m8).trans
        (OtherLegs.of_stack fL iL m9)))))))),
    (OtherLegs.of_stack fS iS m1).trans ((OtherLegs.of_stack fS iS m2).trans (oS3.trans (oS4.trans
      ((OtherLegs.of_stack fS iS m5).trans (oS6.trans (oS7.trans ((OtherLegs.of_stack fS iS m8).trans
        (OtherLegs.of_stack fS iS m9)))))))), ⟨ok3, ok4, vfee, ok6, ok7⟩, h⟩

end Percolator.Verify.AbstractExactCoreSpecTradeHandoff

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeHandoff."
