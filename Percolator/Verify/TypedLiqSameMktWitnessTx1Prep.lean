/-
  Issue #161 (Constructive Tx 1 Helper — Partial Mode-1 Symbolic Execution, `defaultCpiHandler`):
  Proves `handleLiquidate` partial mode-1 execution on Alice (`rawBasis: 1_000_000 -> 600_000`)
  symbolically from a `TxSlotBundle`, with ZERO `decide +kernel` on `SolanaM`/`handleLiquidate`.
-/
import Percolator.Verify.TypedLiqSameMktWitnessDecode
import Percolator.Verify.TypedLiqMode1Chain
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSameMktWitnessTx1Prep

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1StackFrame
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqMode1Chain
open Percolator.Verify.TypedLiquidationExists
open Percolator.Verify.TypedLiqSameMktWitnessData

private instance (L : Leg) (M : Market) (H : PortfolioHeader) : Decidable (SyncFits L M H) := by
  unfold SyncFits
  infer_instance

def wA1Post : PortfolioHeader :=
  { wA1Val with totalMm := 49, totalIm := 97, capital := 11, totalLockedMm := 49 }

def wAL1Post : Leg :=
  { wAL1Val with rawBasis := 600000, cachedMm := 49, cachedIm := 97, lockedMm := 49 }

private theorem mulDiv64_belowSp {a b d r : UInt64} {s t : SvmState} {W : Ptr → Prop}
    (room : StackRoom s 8) (run : LeanSVM.Math.mulDiv64 a b d s = .ok r t) :
    TypedLiqMode1Exists.Below s t W := by
  obtain ⟨-, -, stk, mem⟩ := LeanSVM.Math.mulDiv64_ok_spec a b d r s t room.1 run
  refine ⟨fun x hx => mem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))), ?_⟩
  rcases stk with h | h
  · rw [h]
    exact Nat.le_refl _
  · rw [h]
    exact Nat.le_of_lt (by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hPos : 8 ≤ s.stackSp.toNat := room.1
      have hle : (8 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by omega)
      have := u64_sub_toNat_noWrap hle
      omega)

theorem remMargin_ok {u : SvmState} (hSp : StackRoom u 32) :
    ∃ u1 u2 u3, effQtyCeil 600000 800000 1000000 u = .ok 480000 u1 ∧
      legCloseCap 600000 800000 1000000 u1 = .ok 480000 u2 ∧
      computeMarginWithAdlFloor 480000 800000 1000000 1000 1000 10 u2 = .ok 49 u3 ∧
      StackStep u u3 32 ∧ MemStackOr u u1 (fun _ => False) ∧ MemStackOr u u3 (fun _ => False) ∧
      TypedLiqMode1Exists.Below u u3 (fun _ => False) := by
  obtain ⟨r1, u1, h1, hv1, _, st1, m1, _⟩ :=
    mulDiv64Ceil_succeeds_full 600000 800000 1000000 u (by decide) (by decide) (hSp.mono (by omega))
  have hr1 : r1 = 480000 := UInt64.toNat_inj.mp (hv1.trans (by decide))
  subst hr1
  have rm1 : StackRoom u1 24 := st1.room_after hSp
  obtain ⟨r2, u2, h2, hv2, _, st2, m2, _⟩ :=
    mulDiv64_succeeds_full 600000 800000 1000000 u1 (by decide) (by decide) (rm1.mono (by omega))
  have hr2 : r2 = 480000 := UInt64.toNat_inj.mp (hv2.trans (by decide))
  subst hr2
  have rm2 : StackRoom u2 16 := st2.room_after rm1
  obtain ⟨r3, u2a, h3, hv3, _, st3, m3, _⟩ :=
    mulDiv64Ceil_succeeds_full 480000 1000 POS_SCALE u2 (by decide) (by decide) (rm2.mono (by omega))
  have hr3 : r3 = 480 := UInt64.toNat_inj.mp (hv3.trans (by decide))
  subst hr3
  have rm2a : StackRoom u2a 8 := st3.room_after rm2
  obtain ⟨r4, u3, h4, hv4, _, st4, m4, _⟩ :=
    mulDiv64Ceil_succeeds_full 480 1000 BPS_DEN u2a (by decide) (by decide) rm2a
  have hr4 : r4 = 48 := UInt64.toNat_inj.mp (hv4.trans (by decide))
  subst hr4
  have b1 : TypedLiqMode1Exists.Below u u1 (fun _ => False) := mulDiv64Ceil_belowSp (hSp.mono (by omega)) h1
  have b2 : TypedLiqMode1Exists.Below u1 u2 (fun _ => False) := mulDiv64_belowSp (rm1.mono (by omega)) h2
  have b3 : TypedLiqMode1Exists.Below u2 u2a (fun _ => False) := mulDiv64Ceil_belowSp (rm2.mono (by omega)) h3
  have b4 : TypedLiqMode1Exists.Below u2a u3 (fun _ => False) := mulDiv64Ceil_belowSp rm2a h4
  refine ⟨u1, u2, u3, ?_, ?_, ?_, (st1.trans (st2.trans (st3.trans st4))).mono (by omega),
    memStackOr_false_of_stack m1,
    (memStackOr_false_of_stack m1).trans_same ((memStackOr_false_of_stack m2).trans_same
      ((memStackOr_false_of_stack m3).trans_same (memStackOr_false_of_stack m4))),
    (b1.trans b2).trans (b3.trans b4)⟩
  · unfold effQtyCeil
    simpa only [show ((1000000 : UInt64) == 0) = false from rfl, Bool.false_eq_true,
      show ¬ ((800000 : UInt64) ≥ 1000000) from by decide, ↓reduceIte] using h1
  · unfold legCloseCap
    simpa only [show ((1000000 : UInt64) == 0) = false from rfl, Bool.false_eq_true,
      show ¬ ((800000 : UInt64) ≥ 1000000) from by decide, ↓reduceIte] using h2
  · unfold computeMarginWithAdlFloor computeMarginReq
    simp only [show ((480000 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine bind_step (bind_step h3 h4) (bind_step (checkedAdd64_succeeds 48 1 u3 (by decide)) ?_)
    rfl

theorem freeLeg_noop {p : Ptr} {s : SvmState} {L : Leg}
    (hL : Leg.read s (legPtrAt p 0) = L) (hA : L.active = 1) (hS : L.side = SIDE_LONG) :
    freeLegIfEmpty p 0 s = .ok () s := by
  unfold freeLegIfEmpty
  refine bind_step (fieldRun Leg.active hL) ?_
  rw [hA, ite_eq_left (by decide)]
  refine bind_step (fieldRun Leg.side hL) (bind_step (fieldRun Leg.rawBasis hL)
    (bind_step (fieldRun Leg.posPnl hL) (bind_step (fieldRun Leg.lockedMm hL) ?_)))
  rw [hS]
  simp only [show (SIDE_LONG == SIDE_FLAT) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem wChain0_accts_core :
    wChain0.accts wDexKey = some ⟨wDexKey, wProgId, 1000000, wDexData, false⟩ ∧
    wChain0.accts wMktKey = some ⟨wMktKey, wProgId, 1000000, wMktData, false⟩ ∧
    wChain0.accts wAliceKey = some ⟨wAliceKey, wProgId, 1000000, wAliceData, false⟩ ∧
    wChain0.accts wLiqTokKey = some ⟨wLiqTokKey, splTokenProgId, 1000000, wZeros 165, false⟩ ∧
    wChain0.accts wVaultKey = some ⟨wVaultKey, splTokenProgId, 1000000, wZeros 165, false⟩ ∧
    wChain0.accts wTakerKey = some ⟨wTakerKey, wProgId, 1000000, wTakerData, false⟩ ∧
    wChain0.accts wBobKey = some ⟨wBobKey, wProgId, 1000000, wBobData, false⟩ ∧
    wChain0.accts wMintKey = some ⟨wMintKey, splTokenProgId, 1000000, wZeros 82, false⟩ ∧
    wChain0.accts splTokenProgId = some ⟨splTokenProgId, systemProgId, 1000000, .empty, true⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def tx1PostSettle (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr) :
    SolanaM Unit := do
  let freshCtx ← mode1Setup mkt pid tokProg
  checkAllLegsFreshLoop (AccountView.dataPtr victim) freshCtx 100 0 false
  TypedLiqPhases.liqPostFresh dex mkt victim liqTok mint vault tokProg
    (legPtrAt (AccountView.dataPtr victim) 0) 0 400000 600000 0 60 81 0 1 SIDE_LONG
    (TypedLiqPhases.liqTail dex mkt victim tokProg pid 9 0 1 SIDE_LONG 400000 100 1 freshCtx 0)

theorem tx1_debit_alice_ok {d m p : Ptr} {s0 u4 : SvmState}
    (pf : PFrame d m p)
    (cT : Ctx s0 u4 d m p (legPtrAt p 0) wD1Val (bumped wM1Val) wA1Val wAL1Val)
    (roomU4 : StackRoom u4 64) :
    ∃ sPost,
      debitLegRaw m p 0 400000 100 u4 = .ok () sPost ∧
      freeLegIfEmpty p 0 sPost = .ok () sPost ∧
      Ctx s0 sPost d m p (legPtrAt p 0) wD1Val (bumped wM1Val) wA1Post wAL1Post := by
  have fT := pf.leg (by decide : (0 : UInt64).toNat < 8)
  obtain ⟨sD1, rD1, spD1, cD1⟩ := ctx_set_Leg_rawBasis fT cT 600000
  have roomD1 : StackRoom sD1 64 := roomU4.of_sp_eq spD1
  obtain ⟨rE, sP1, hE0, hvE, _, stE, mE, _⟩ :=
    mulDiv64Ceil_succeeds_full 600000 800000 1000000 sD1 (by decide) (by decide) (roomD1.mono (by omega))
  have hrE : rE = 480000 := UInt64.toNat_inj.mp (hvE.trans (by decide))
  subst hrE
  have roomP1 : StackRoom sP1 56 := stE.room_after roomD1
  obtain ⟨rM1, sP1a, hM1, hvM1, _, stM1, mM1, _⟩ :=
    mulDiv64Ceil_succeeds_full 480000 1000 POS_SCALE sP1 (by decide) (by decide) (roomP1.mono (by omega))
  have hrM1 : rM1 = 480 := UInt64.toNat_inj.mp (hvM1.trans (by decide))
  subst hrM1
  have roomP1a : StackRoom sP1a 48 := stM1.room_after roomP1
  obtain ⟨rM2, sP2, hM2, hvM2, _, stM2, mM2, _⟩ :=
    mulDiv64Ceil_succeeds_full 480 1000 BPS_DEN sP1a (by decide) (by decide) (roomP1a.mono (by omega))
  have hrM2 : rM2 = 48 := UInt64.toNat_inj.mp (hvM2.trans (by decide))
  subst hrM2
  have roomP2 : StackRoom sP2 40 := stM2.room_after roomP1a
  obtain ⟨rI1, sP3, hI1, hvI1, _, stI1, mI1, _⟩ :=
    mulDiv64Ceil_succeeds_full 480000 1000 POS_SCALE sP2 (by decide) (by decide) (roomP2.mono (by omega))
  have hrI1 : rI1 = 480 := UInt64.toNat_inj.mp (hvI1.trans (by decide))
  subst hrI1
  have roomP3 : StackRoom sP3 32 := stI1.room_after roomP2
  obtain ⟨rI2, sP4, hI2, hvI2, _, stI2, mI2, _⟩ :=
    mulDiv64Ceil_succeeds_full 480 2000 BPS_DEN sP3 (by decide) (by decide) (roomP3.mono (by omega))
  have hrI2 : rI2 = 96 := UInt64.toNat_inj.mp (hvI2.trans (by decide))
  subst hrI2
  have hEffP : effQtyCeil 600000 800000 1000000 sD1 = .ok 480000 sP1 := by
    unfold effQtyCeil
    simpa only [show ((1000000 : UInt64) == 0) = false from rfl, Bool.false_eq_true,
      show ¬ ((800000 : UInt64) ≥ 1000000) from by decide, ↓reduceIte] using hE0
  have hMmP : computeMarginWithAdlFloor 480000 800000 1000000 1000 1000 10 sP1 = .ok 49 sP2 := by
    unfold computeMarginWithAdlFloor computeMarginReq
    simp only [show ((480000 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact bind_step (bind_step hM1 hM2) (bind_step (checkedAdd64_succeeds 48 1 sP2 (by decide)) rfl)
  have hImP : computeMarginWithAdlFloor 480000 800000 1000000 1000 2000 10 sP2 = .ok 97 sP4 := by
    unfold computeMarginWithAdlFloor computeMarginReq
    simp only [show ((480000 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact bind_step (bind_step hI1 hI2) (bind_step (checkedAdd64_succeeds 96 1 sP4 (by decide)) rfl)
  have cP1 := cD1.stackOnly fT (memStackOr_false_of_stack mE)
  have cP2 := cP1.stackOnly fT ((memStackOr_false_of_stack mM1).trans_same (memStackOr_false_of_stack mM2))
  have cP4 := cP2.stackOnly fT ((memStackOr_false_of_stack mI1).trans_same (memStackOr_false_of_stack mI2))
  obtain ⟨s5, r5, _, c5⟩ := ctx_set_PortfolioHeader_totalMm fT cP4 49
  obtain ⟨s6, r6, _, c6⟩ := ctx_set_PortfolioHeader_totalIm fT c5 97
  obtain ⟨s7, r7, _, c7⟩ := ctx_set_Leg_cachedMm fT c6 49
  obtain ⟨s8, r8, _, c8⟩ := ctx_set_Leg_cachedIm fT c7 97
  obtain ⟨s9, r9, _, c9⟩ := ctx_set_Leg_lastRefreshSlot fT c8 100
  obtain ⟨s10, r10, _, c10⟩ := ctx_set_Leg_bankruptMark fT c9 0
  obtain ⟨s11, r11, _, c11⟩ := ctx_set_Leg_postOracle fT c10 1
  obtain ⟨s12, r12, _, c12⟩ := ctx_set_Leg_lockedMm fT c11 49
  obtain ⟨_, s13, r13, _, c13⟩ := ctx_sub_PortfolioHeader_totalLockedMm fT c12 11 (by decide)
  obtain ⟨_, sPost, r14, _, cDeb⟩ := ctx_add_PortfolioHeader_capital fT c13 11 (by decide)
  have syncRun : syncLegMargins m p 0 100 sD1 = .ok () sPost := by
    unfold syncLegMargins
    refine bind_step (fieldRun Leg.cachedMm cD1.rl) (bind_step (fieldRun Leg.cachedIm cD1.rl)
      (bind_step (fieldRun Leg.side cD1.rl) (bind_step (fieldRun Leg.rawBasis cD1.rl)
      (bind_step (fieldRun Market.oiLong cD1.rm (action := loadU64 _ _))
      (bind_step (fieldRun Market.rawBasisLong cD1.rm (action := loadU64 _ _))
      (bind_step (by
        simp only [show (wAL1Val.side != SIDE_FLAT && decide ((600000 : UInt64) > 0)) = true from by decide]
        exact hEffP)
      (bind_step (fieldRun Market.markPrice cP1.rm) (bind_step (fieldRun Market.minMm cP1.rm)
      (bind_step (fieldRun Market.mmBps cP1.rm) (bind_step hMmP
      (bind_step (fieldRun Market.imBps cP2.rm) (bind_step hImP
      (bind_step (fieldRun PortfolioHeader.totalMm cP4.rh) (bind_step (fieldRun PortfolioHeader.totalIm cP4.rh)
      (bind_step (checkedAdd64_succeeds 0 49 sP4 (by decide)) (bind_step (checkedAdd64_succeeds 0 97 sP4 (by decide))
      (bind_step r5 (bind_step r6 (bind_step r7 (bind_step r8 (bind_step r9 (bind_step r10
      (bind_step (fieldRun Market.lastOracleSlot c10.rm) (bind_step r11 (bind_step (fieldRun Leg.lockedMm c11.rl)
      (bind_step r12 (bind_step r13 (bind_step r14 rfl))))))))))))))))))))))))))))
  have debRun : debitLegRaw m p 0 400000 100 u4 = .ok () sPost := by
    unfold debitLegRaw
    refine bind_step (fieldRun Leg.rawBasis cT.rl) (bind_step rD1 ?_)
    exact syncRun
  have hDebH : PortfolioHeader.read sPost p = wA1Post := by
    rw [cDeb.rh]
    decide
  have hDebL : Leg.read sPost (legPtrAt p 0) = wAL1Post := by
    rw [cDeb.rl]
    decide
  exact ⟨sPost, debRun, freeLeg_noop hDebL (by decide) (by decide), ⟨cDeb.rd, cDeb.rm, hDebH, hDebL, cDeb.w⟩⟩

def wB1 : TxSlotBundle wChain0 wMetas1 wSg1 wIx1 wProgId 9 :=
  mkCanonBundle (k := 9) wBounds0.1 (by decide)

theorem wB1_nonDup (j : Fin 9) : wB1.nonDup j = true := by
  have keysN : (wMetas1.map TxAccMeta.key).Nodup := by decide
  simp only [wB1, mkCanonBundle, Bool.not_eq_true']
  exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup wChain0 _ _ keysN j.val
    (Nat.lt_of_lt_of_le j.isLt (by decide))

theorem wB1_writable (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 3, 5, 7]) :
    metaIsWritable wMetas1 (wB1.key j) = true := by
  apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt wB1.hLen)
  match j with
  | 0 | 1 | 2 | 3 | 5 | 7 => rfl
  | 4 | 6 | 8 => exact absurd hj (by decide)

theorem wSz0_data :
    wDexData.size = Dex.size.toNat ∧ wMktData.size = Market.size.toNat ∧
    wAliceData.size = portfolioLayout.totalSize.toNat ∧
    wTakerData.size = portfolioLayout.totalSize.toNat :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Percolator.Verify.TypedLiqSameMktWitnessTx1Prep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessTx1Prep."
