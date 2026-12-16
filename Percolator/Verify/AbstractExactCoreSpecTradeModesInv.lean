import Percolator.Verify.AbstractExactCoreSpecTradeModesNat

/-!
# Invariant preservation for the `tradeCore` mode models

`LegWellFormed` and `FrontedDebtInv` across every `tradeCore` mode (including the final
`freeLegIfEmpty`), capital / locked-margin conservation of the bilateral reduction, and conservation of
the Dex capital + rewards buckets across the fee blocks. No `SvmState` appears here.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeModesInv

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradeAlgebra
open Percolator.Verify.AbstractExactCoreSpecTradeBilatAlgebra
open Percolator.Verify.AbstractExactCoreSpecTradePrims Percolator.Verify.AbstractExactCoreSpecTradeFee
open Percolator.Verify.AbstractExactCoreSpecTradeStack Percolator.Verify.AbstractExactCoreSpecTradeOpen
open Percolator.Verify.AbstractExactCoreSpecTradeHandoff Percolator.Verify.AbstractExactCoreSpecTradeClose
open Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra Percolator.Verify.AbstractExactCoreSpecTradeModesNat
open Percolator.Verify.AbstractCoreSpecDefs (LegWellFormed)
open Percolator.Verify.TypedResolveFrontedDebt (FrontedDebtInv)
open Percolator.Verify.TypedPnlSolvent (legUnreal sideUnreal unrealLong unrealShort)
open Percolator.Verify.TypedChainComposition (AccountDb)


theorem freedLeg_legWellFormed {pid : Pubkey} {c : AccountDb} (L : Leg) (wf : LegWellFormed pid c L) :
    LegWellFormed pid c (freedLeg L) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [freedLeg_side]
    exact wf.1
  · rw [freedLeg_side, freedLeg_rawBasis]
    exact wf.2.1
  · intro hact
    by_cases h : L.active ≠ 0 ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.posPnl = 0 ∧ L.lockedMm = 0
    · rw [freedLeg, ite_eq_left h] at hact
      exact absurd hact (by simp [zeroLeg])
    · rw [freedLeg, ite_eq_right h] at hact ⊢
      exact wf.2.2 hact

/-- `FrontedDebtInv` only reads `realizedPool`, `insFronted`, `totalPosPnl`, `kLong` and `kShort`. -/
theorem frontedDebt_of_money {A B : Market} {legs legs' : List Leg} {U : Nat}
    (e : A.realizedPool = B.realizedPool ∧ A.insFronted = B.insFronted ∧ A.totalPosPnl = B.totalPosPnl ∧
      A.kLong = B.kLong ∧ A.kShort = B.kShort)
    (hL : sideUnreal SIDE_LONG B.kLong.toNat legs' = sideUnreal SIDE_LONG B.kLong.toNat legs)
    (hS : sideUnreal SIDE_SHORT B.kShort.toNat legs' = sideUnreal SIDE_SHORT B.kShort.toNat legs)
    (h : FrontedDebtInv B legs U) : FrontedDebtInv A legs' U := by
  obtain ⟨rp, insF, tpp, kl, ks⟩ := e
  unfold FrontedDebtInv unrealLong unrealShort at h ⊢
  rw [rp, insF, tpp, kl, ks, hL, hS]
  exact h

/-- `FrontedDebtInv` only reads the five debt-relevant market fields that `MktCore` pins. -/
theorem frontedDebt_of_core {A B : Market} {legs legs' : List Leg} {U : Nat} (e : MktCore A B)
    (hL : sideUnreal SIDE_LONG B.kLong.toNat legs' = sideUnreal SIDE_LONG B.kLong.toNat legs)
    (hS : sideUnreal SIDE_SHORT B.kShort.toNat legs' = sideUnreal SIDE_SHORT B.kShort.toNat legs)
    (h : FrontedDebtInv B legs U) : FrontedDebtInv A legs' U := by
  obtain ⟨-, -, -, -, -, -, m⟩ := e
  exact frontedDebt_of_money m hL hS h

theorem open_core_full (T : TradeState) (qty px cur : UInt64) :
    (openModel T qty px cur).mkt.realizedPool = T.mkt.realizedPool ∧
    (openModel T qty px cur).mkt.insFronted = T.mkt.insFronted ∧
    (openModel T qty px cur).mkt.totalPosPnl = T.mkt.totalPosPnl ∧
    (openModel T qty px cur).mkt.kLong = T.mkt.kLong ∧
    (openModel T qty px cur).mkt.kShort = T.mkt.kShort := by
  exact open_mkt_money T qty px cur

variable {T : TradeState} {mode : UInt8} {qty px oiSide x redL redS : UInt64} (cur : UInt64)

theorem handoff_frontedDebt {legs legs' : List Leg} {U : Nat}
    (hL : sideUnreal SIDE_LONG T.mkt.kLong.toNat legs' = sideUnreal SIDE_LONG T.mkt.kLong.toNat legs)
    (hS : sideUnreal SIDE_SHORT T.mkt.kShort.toNat legs' = sideUnreal SIDE_SHORT T.mkt.kShort.toNat legs)
    (h : FrontedDebtInv T.mkt legs U) :
    FrontedDebtInv (freeL (handoffModel T mode qty px cur oiSide x)).mkt legs' U := by
  exact frontedDebt_of_core (handoff_core T mode qty px cur oiSide x) hL hS h

theorem open_frontedDebt {legs legs' : List Leg} {U : Nat}
    (hL : sideUnreal SIDE_LONG T.mkt.kLong.toNat legs' = sideUnreal SIDE_LONG T.mkt.kLong.toNat legs)
    (hS : sideUnreal SIDE_SHORT T.mkt.kShort.toNat legs' = sideUnreal SIDE_SHORT T.mkt.kShort.toNat legs)
    (h : FrontedDebtInv T.mkt legs U) : FrontedDebtInv (openModel T qty px cur).mkt legs' U := by
  exact frontedDebt_of_money (open_mkt_money T qty px cur) hL hS h

theorem close_frontedDebt {legs legs' : List Leg} {U : Nat}
    (hL : sideUnreal SIDE_LONG T.mkt.kLong.toNat legs' = sideUnreal SIDE_LONG T.mkt.kLong.toNat legs)
    (hS : sideUnreal SIDE_SHORT T.mkt.kShort.toNat legs' = sideUnreal SIDE_SHORT T.mkt.kShort.toNat legs)
    (h : FrontedDebtInv T.mkt legs U) :
    FrontedDebtInv (freeS (freeL (closeModel T qty px cur redL redS))).mkt legs' U := by
  show FrontedDebtInv (closeModel T qty px cur redL redS).mkt legs' U
  rw [(close_frame T qty px cur redL redS).1]
  exact bilat_frontedDebt cur hL hS h

theorem handoff_legWellFormed {pid : Pubkey} {c : AccountDb} {oi rM : UInt64}
    (bnd : SideCapOk oi rM T.legL.rawBasis qty x) (ok : HandoffOk T mode qty px cur oiSide x)
    (wfL : LegWellFormed pid c T.legL) (wfS : LegWellFormed pid c T.legS) :
    LegWellFormed pid c (freeL (handoffModel T mode qty px cur oiSide x)).legL ∧
    LegWellFormed pid c (freeL (handoffModel T mode qty px cur oiSide x)).legS := by
  have xpos : 0 < x.toNat := bnd.2.2.1
  have le : x ≤ T.legL.rawBasis := UInt64.le_iff_toNat_le.mpr bnd.2.2.2.1
  have ov := ok.credit.raw
  rw [handoff_feed_legS] at ov
  have ne : T.legS.rawBasis + x ≠ 0 := fun e => by
    have z := congrArg UInt64.toNat e
    rw [u64_add_toNat ov] at z
    simp only [UInt64.toNat_zero] at z
    omega
  constructor
  · show LegWellFormed pid c (freedLeg (handoffModel T mode qty px cur oiSide x).legL)
    rw [handoff_legL_eq]
    exact freedLeg_legWellFormed _ (debited_legWellFormed _ _ _ _ _ le wfL)
  · show LegWellFormed pid c (syncLeg _ _
      (creditedRaw _ (handoffFeed T mode qty px cur oiSide x).legS _ x) cur)
    rw [handoff_feed_legS]
    exact credited_legWellFormed _ _ _ _ _ _ _ (by
      split
      · exact Or.inl rfl
      · exact Or.inr rfl) ne wfS

theorem open_legWellFormed {pid : Pubkey} {c : AccountDb} (hq : qty > 0) (ok : OpenOk T qty px)
    (wfL : LegWellFormed pid c T.legL) (wfS : LegWellFormed pid c T.legS) :
    LegWellFormed pid c (openModel T qty px cur).legL ∧
    LegWellFormed pid c (openModel T qty px cur).legS := by
  obtain ⟨pL, pS⟩ := open_paid_legs T qty px
  obtain ⟨geL, geS⟩ := open_add_ge ok.guards
  have qpos : 0 < qty.toNat := UInt64.lt_iff_toNat_lt.mp hq
  have ovL := ok.creditL.raw
  have ovS := ok.creditS.raw
  rw [pL] at ovL
  rw [pS] at ovS
  have neL : T.legL.rawBasis + openAddL T.mkt qty ≠ 0 := fun e => by
    have z := congrArg UInt64.toNat e
    rw [u64_add_toNat ovL] at z
    simp only [UInt64.toNat_zero] at z
    omega
  have neS : T.legS.rawBasis + openAddS T.mkt qty ≠ 0 := fun e => by
    have z := congrArg UInt64.toNat e
    rw [u64_add_toNat ovS] at z
    simp only [UInt64.toNat_zero] at z
    omega
  constructor
  · show LegWellFormed pid c (syncLeg _ _ (creditedRaw _ (openPaid T qty px).legL SIDE_LONG _) cur)
    rw [pL]
    exact credited_legWellFormed _ _ _ _ _ _ _ (Or.inl rfl) neL wfL
  · show LegWellFormed pid c (syncLeg _ _ (creditedRaw _ (openPaid T qty px).legS SIDE_SHORT _) cur)
    rw [pS]
    exact credited_legWellFormed _ _ _ _ _ _ _ (Or.inr rfl) neS wfS

theorem close_legWellFormed {pid : Pubkey} {c : AccountDb} (ok : CloseOk T qty px cur redL redS)
    (wfL : LegWellFormed pid c T.legL) (wfS : LegWellFormed pid c T.legS) :
    LegWellFormed pid c (freeS (freeL (closeModel T qty px cur redL redS))).legL ∧
    LegWellFormed pid c (freeS (freeL (closeModel T qty px cur redL redS))).legS := by
  obtain ⟨-, eL, eS, -⟩ := close_frame T qty px cur redL redS
  obtain ⟨a, b⟩ := bilat_legWellFormed cur ok.bilat.guards wfL wfS
  constructor
  · show LegWellFormed pid c (freedLeg (closeModel T qty px cur redL redS).legL)
    rw [eL]
    exact freedLeg_legWellFormed _ a
  · show LegWellFormed pid c (freedLeg (closeModel T qty px cur redL redS).legS)
    rw [eS]
    exact freedLeg_legWellFormed _ b

/-- The bilateral reduction conserves `capital + totalLockedMm` on both headers. -/
theorem bilat_capital_conserved (ok : BilatOk T qty redL redS) :
    (bilatModel T qty redL redS cur).hdrL.capital.toNat +
        (bilatModel T qty redL redS cur).hdrL.totalLockedMm.toNat =
      T.hdrL.capital.toNat + T.hdrL.totalLockedMm.toNat ∧
    (bilatModel T qty redL redS cur).hdrS.capital.toNat +
        (bilatModel T qty redL redS cur).hdrS.totalLockedMm.toNat =
      T.hdrS.capital.toNat + T.hdrS.totalLockedMm.toNat := by
  unfold bilatModel debitS debitL
  exact ⟨(syncHdr_capital_conserved _ _ _ cur ok.debitL.lock).1,
    (syncHdr_capital_conserved _ _ _ cur ok.debitS.lock).1⟩

/-- The buyer fee of a hand-off moves value from `totalCapital` to `totalRewards` one for one. -/
theorem handoff_dex_buckets (ok : HandoffOk T mode qty px cur oiSide x) :
    (handoffModel T mode qty px cur oiSide x).dex.totalCapital.toNat +
        (handoffModel T mode qty px cur oiSide x).dex.totalRewards.toNat =
      T.dex.totalCapital.toNat + T.dex.totalRewards.toNat := by
  have eD : (handoffPaid (debitL T x cur) mode qty px).dex = T.dex :=
    (handoffPaid_frame (debitL T x cur) mode qty px).2.2.2
  have e : (handoffModel T mode qty px cur oiSide x).dex =
      (feeBuyer (handoffPaid (debitL T x cur) mode qty px) (handoffFee T mode qty px cur x) qty px
        oiSide).dex := rfl
  rw [e]
  unfold feeBuyer
  by_cases hp : handoffFee T mode qty px cur x > 0
  · obtain ⟨-, fo⟩ := ok.fee hp
    have c := fo.cap
    have w := fo.rewD
    simp only [hp, ↓reduceIte, feeCredited]
    rw [u64_sub_toNat c, u64_add_toNat w]
    rw [eD] at c ⊢
    omega
  · simp only [hp, ↓reduceIte]
    rw [eD]

/-- The two-sided fee of an open moves value from `totalCapital` to `totalRewards` one for one. -/
theorem open_dex_buckets (ok : OpenOk T qty px) :
    (openModel T qty px cur).dex.totalCapital.toNat + (openModel T qty px cur).dex.totalRewards.toNat =
      T.dex.totalCapital.toNat + T.dex.totalRewards.toNat := by
  have eD : (spreadModel T qty px).dex = T.dex := (spreadModel_frame T qty px).1
  have e : (openModel T qty px cur).dex =
      (feeBoth (spreadModel T qty px) (feeVal T.mkt qty) qty px (openOiRef T.mkt qty)).dex := rfl
  rw [e]
  unfold feeBoth
  by_cases hp : feeVal T.mkt qty > 0
  · obtain ⟨-, -, -, fo⟩ := ok.fee hp
    have c := fo.cap
    have w := fo.rewD
    simp only [hp, ↓reduceIte, feeCredited]
    rw [u64_sub_toNat c, u64_add_toNat w]
    rw [eD] at c ⊢
    omega
  · simp only [hp, ↓reduceIte]
    rw [eD]

end Percolator.Verify.AbstractExactCoreSpecTradeModesInv

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeModesInv."
