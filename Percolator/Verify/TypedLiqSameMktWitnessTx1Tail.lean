/-
  Issue #161 (Constructive Tx 1 Tail — Partial Mode-1 Symbolic Execution, `defaultCpiHandler`):
  Proves `tx1_mode1_tail`: settles Alice, runs freshness/remMargin/taker-alloc/credit/IM,
  and delegates final victim debit + sync to `tx1_debit_alice_ok`.
-/
import Percolator.Verify.TypedLiqSameMktWitnessTx1Prep
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSameMktWitnessTx1Tail

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedLiqChainCommit
open Percolator.Verify.TypedLiqMode1Chain Percolator.Verify.TypedLiquidationExists
open Percolator.Verify.TypedLiqSameMktWitnessData Percolator.Verify.TypedLiqSameMktWitnessTx1Prep

theorem tx1_mode1_tail
    {dex mkt victim liqTok mint vault tokProg kp ko : AccountView} {pid : Ptr} {clk : SvmState}
    (qf : TypedTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (AccountView.dataPtr kp))
    (ctx : Ctx clk clk (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) 0) wD1Val wM1Val wA1Val wAL1Val)
    (kctx : Ctx clk clk (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr kp) (legPtrAt (AccountView.dataPtr kp) 0) wD1Val wM1Val wT1Val default)
    (legs : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      Leg.read clk (legPtrAt (AccountView.dataPtr victim) j) = default)
    (legsK : ∀ j : UInt64, j.toNat < 8 →
      Leg.read clk (legPtrAt (AccountView.dataPtr kp) j) = default)
    (roomClk : StackRoom clk 2048) (hMktNz : mkt ≠ 0)
    (keyValid : SpanValid (AccountView.keyPtr mkt) 32)
    (keyDisj : spansDisjoint (AccountView.dataPtr kp) PflOff.size (AccountView.keyPtr mkt) 32)
    (pubkeys : ∀ u, MemStackOr clk u
      (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
      readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
      u.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
      readPubkey u (AccountView.keyPtr mkt) = wMktKey)
    (nextC : ∀ u, MemStackOr clk u
      (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
      AccountView.nextCursor tokProg u = .ok kp u ∧ AccountView.nextCursor kp u = .ok ko u)
    (kpGuards : ∀ u, MemStackOr clk u
      (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
      PortfolioHeader.read u (AccountView.dataPtr kp) = wT1Val →
      requireNonDup kp PErr.aliasedAccounts u = .ok () u ∧
      requireNonDup ko PErr.aliasedAccounts u = .ok () u ∧
      (requireSigner ko) u = .ok () u ∧ (requireWritable kp) u = .ok () u ∧
      requireKeyNe (AccountView.keyPtr victim) (AccountView.keyPtr kp) PErr.aliasedAccounts u = .ok () u ∧
      checkOwnedMagic kp pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic u = .ok () u ∧
      PortfolioHeader.require_dex (AccountView.dataPtr kp) (AccountView.keyPtr dex) PErr.dexMismatch u = .ok () u ∧
      PortfolioHeader.require_owner (AccountView.dataPtr kp) (AccountView.keyPtr ko) PErr.ownerMismatch u = .ok () u) :
    ∃ t sPost,
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) 0 100 false clk = .ok 0 t ∧
      Ctx clk t (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) 0) wD1Val wM1Val wA1Val wAL1Val ∧
      tx1PostSettle dex mkt victim liqTok mint vault tokProg pid t = .ok () sPost ∧
      Dex.read sPost (AccountView.dataPtr dex) = wD1Val ∧
      Market.read sPost (AccountView.dataPtr mkt) = bumped wM1Val ∧
      PortfolioHeader.read sPost (AccountView.dataPtr victim) = wA1Post ∧
      Leg.read sPost (legPtrAt (AccountView.dataPtr victim) 0) = wAL1Post ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
        Leg.read sPost (legPtrAt (AccountView.dataPtr victim) j) = default) ∧
      MemStackOr clk sPost
        (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr victim) (AccountView.dataPtr kp)) := by
  have pf := qf.pfL
  have pf7 := qf.pfS
  have fT := pf.leg (by decide : (0 : UInt64).toNat < 8)
  have fK := pf7.leg (by decide : (0 : UInt64).toNat < 8)
  obtain ⟨t, nM, nI, settle, vM, vI, ct0⟩ := settleAndRefreshLeg_open_settled_exists pf (by decide) 100 false ctx
    (roomClk.mono (by omega)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnM : nM = 81 := UInt64.toNat_inj.mp (vM.trans (by decide))
  have hnI : nI = 161 := UInt64.toNat_inj.mp (vI.trans (by decide))
  subst hnM
  subst hnI
  have hReb : lockRebal wAL1Val.lockedMm 81 wA1Val.capital wA1Val.totalLockedMm = (60, 0, 60) := by decide
  have hEqH : { wA1Val with
      totalMm := (if wA1Val.totalMm ≥ wAL1Val.cachedMm then wA1Val.totalMm - wAL1Val.cachedMm else 0) + 81
      totalIm := (if wA1Val.totalIm ≥ wAL1Val.cachedIm then wA1Val.totalIm - wAL1Val.cachedIm else 0) + 161
      capital := 0, totalLockedMm := 60 } = wA1Val := by decide
  have hEqL : { wAL1Val with
      cachedMm := 81, cachedIm := 161, lastRefreshSlot := 100, bankruptMark := 0
      postOracle := if (wM1Val.lastOracleSlot == 100) = true then 1 else 0, lockedMm := 60 } = wAL1Val := by decide
  have ct : Ctx clk t (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) 0) wD1Val wM1Val wA1Val wAL1Val := by
    simpa only [hReb, hEqH, hEqL] using ct0
  have st1 : StackStep clk t 56 :=
    ((TypedTradeWire1.settle_idk pf (by decide) 100 false).run (fun _ => roomClk.mono (by omega)) settle).1
  have roomT : StackRoom t 1992 := st1.room_after (roomClk.mono (by omega))
  obtain ⟨_, nz, ast, amem⟩ := freshSetup_exists mkt pid 0 0 t (roomT.mono (by omega))
  have setup := mode1_setup (mkt := mkt) (pid := pid) (tp := tokProg) (kp := kp) (ko := ko)
    (roomT.mono (by omega)) fun u hU =>
      nextC u (quadL qf (by decide) ((op17_wall_of_ctx fT ct).trans_same (hU.weaken fun _ => False.elim)))
  have ca := ct.stackOnly fT amem
  have aroom : StackRoom (freshSetupState mkt pid 0 0 t) 1944 :=
    (st1.trans ast).room_after (roomClk.mono (by omega))
  obtain ⟨r0, r1, r2, r3⟩ := freshSetup_reads mkt pid t (roomT.mono (by omega))
  obtain ⟨ownA, szA, mkeyA⟩ := pubkeys (freshSetupState mkt pid 0 0 t) (quadL qf (by decide) (op17_wall_of_ctx fT ca))
  have factsT := liveFacts ca fT.vl
    (pid := (freshSetupState mkt pid 0 0 t).readU64 (freshSetupState mkt pid 0 0 t).stackSp) (slot := 100)
    (by
      rw [r0]
      exact ownA) szA rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
  have suppliedT := suppliedOf mkt hMktNz factsT r2 r1 r3 (mkeyA.trans (congrArg Leg.market ca.rl).symm)
  obtain ⟨sB, fresh, cb, broom⟩ := checkAllLegsFreshLoop_single_live_exists pf (by decide) ca _ 100 nz
    (aroom.mono (by omega)) rfl (fun j hj ne => by
      rw [legs j hj ne]
      decide) suppliedT
  have bstep := TypedTradeWire3.checkAllLegsFreshLoop_stepB pf _ 100 0 false (aroom.mono (by decide)) fresh
  obtain ⟨eff, sE, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm { wAL1Val with rawBasis := 400000 }
    (by decide) (by decide) (broom.mono (by omega))
  have ce := cb.stackOnly fT effStep.2.1
  have eroom : StackRoom sE 72 := effStep.1.room_after (broom.mono (by omega))
  have hEff320 : eff = 320000 := UInt64.toNat_inj.mp (effVal.trans (by decide))
  subst hEff320
  obtain ⟨notional, sV, notRun, _, _, notStep, notMem, _⟩ :=
    mulDiv64Ceil_succeeds_full 320000 wM1Val.markPrice POS_SCALE sE (by decide) (by decide) (eroom.mono (by omega))
  have cv := ce.stackOnly fT (memStackOr_false_of_stack notMem)
  have b192 : StackStep (freshSetupState mkt pid 0 0 t) sB 192 := bstep.1.1
  have vroom : StackRoom sV 1600 :=
    (b192.trans (effStep.1.trans notStep)).room_after (aroom.mono (by decide))
  obtain ⟨sR1, sR2, sR3, hEffRem, hCapRem, hMmRem, stRem, _, memRem, belRem⟩ := remMargin_ok (vroom.mono (by omega))
  have cr := cv.stackOnly fT memRem
  have rroom : StackRoom sR3 1500 := stRem.room_after (vroom.mono (by omega))
  have bAB : Below (freshSetupState mkt pid 0 0 t) sB
      (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr kp)) := ⟨TypedTradeWire3.StepOKB.weaken bstep.1, bstep.1.1.2⟩
  have bBE : Below sB sE
      (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr kp)) := sideEffQty_belowSp (broom.mono (by omega)) effRun
  have bEV : Below sE sV
      (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr kp)) := mulDiv64Ceil_belowSp (eroom.mono (by omega)) notRun
  have belowAR : Below (freshSetupState mkt pid 0 0 t) sR3
      (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr kp)) :=
    (bAB.trans bBE).trans (bEV.trans (Below.weaken (fun _ => False.elim) belRem))
  have kleg (j : UInt64) (hj : j.toNat < 8) : Leg.read sR3 (legPtrAt (AccountView.dataPtr kp) j) = default :=
    (foreign_leg qf (by decide) hj (op17_wall_of_ctx fT cr)).trans (legsK j hj)
  have ckr := Ctx.foreign qf (by decide) (by decide) cr kctx
  obtain ⟨_, _, mkeyR⟩ := pubkeys sR3 (quadL qf (by decide) (op17_wall_of_ctx fT cr))
  obtain ⟨u1, alloc, c1, sp1⟩ := findOrAllocLegSlot_alloc_exists pf7 (by decide) ckr
    (AccountView.keyPtr mkt) wM1Val.marketId keyValid keyDisj.symm
    (fun j hj => by
      rw [kleg j hj]
      decide)
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) (by decide)
  rw [mkeyR] at c1
  have room1 : StackRoom u1 1500 := rroom.of_sp_eq sp1
  obtain ⟨u2, settleK, c2, sp2⟩ := settleAndRefreshLeg_flat_exists pf7 (by decide) 100 false c1
    (room1.mono (by omega)) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have room2 : StackRoom u2 1500 := room1.of_sp_eq sp2
  obtain ⟨u3, nK, nIK, credit, hK, hIK, cr3⟩ := creditLegRaw_exists pf7 (by decide) 100 SIDE_LONG 400000 c2
    (room2.mono (by omega)) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  have fcr := TypedKernelInvPfl.rawLeg_frame (side := some SIDE_LONG) pf7 (by decide) (room2.mono (by omega)) credit
  have room3 : StackRoom u3 1400 := fcr.stack.room_after (room2.mono (by omega))
  have belowAU3 : Below (freshSetupState mkt pid 0 0 t) u3
      (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr kp)) :=
    ((belowAR.trans (Below.weaken (fun _ hx => Or.inr (Or.inr (Or.inr hx)))
      (findOrAllocLegSlot_belowSp pf7 alloc))).trans
      (Below.weaken (fun _ hx => hx.elim Or.inl fun hy => hy.elim (fun hz => Or.inr (Or.inl hz))
        fun hz => Or.inr (Or.inr (Or.inr hz)))
        (settleAndRefreshLeg_belowSp pf7 (by decide) (room1.mono (by omega)) settleK))).trans
      (Below.weaken (fun _ hx => hx.elim (fun hz => Or.inr (Or.inl hz)) fun hz => Or.inr (Or.inr (Or.inr hz)))
        ⟨fcr.mem, fcr.stack.2⟩)
  have wU3 := (quadL qf (by decide) (op17_wall_of_ctx fT cr)).trans_same
    (quadR qf (by decide) (op17_wall_of_ctx fK cr3))
  obtain ⟨ownK, szK, mkeyK⟩ := pubkeys u3 wU3
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hHi : STACK_MEM_HI.toNat = 12884901888 := rfl
  have rl1 : 1992 ≤ t.stackSp.toNat := roomT.1
  have rl2 : t.stackSp.toNat ≤ 12884901888 := roomT.2
  have tsp : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have asp' : (freshSetupState mkt pid 0 0 t).stackSp.toNat = t.stackSp.toNat - 48 := by
    have hsp : (freshSetupState mkt pid 0 0 t).stackSp = t.stackSp - 8 - 40 := by
      simp only [freshSetupState, writeU64_stackSp]
    have h2 : (t.stackSp - 8 - 40).toNat = (t.stackSp - 8).toNat - 40 := u64_sub_toNat_noWrap (by omega)
    rw [hsp, h2, tsp]
    omega
  have nq (x : Ptr) (hx : x.toNat < STACK_MEM_HI.toNat) := stack_not_wall qf hx
  have cell (o : UInt64) (ho : o.toNat ≤ 40) : u3.readU64 ((freshSetupState mkt pid 0 0 t).stackSp + o) =
      (freshSetupState mkt pid 0 0 t).readU64 ((freshSetupState mkt pid 0 0 t).stackSp + o) := by
    have hAdd : ((freshSetupState mkt pid 0 0 t).stackSp + o).toNat =
        (freshSetupState mkt pid 0 0 t).stackSp.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact cell_eq belowAU3 (by omega) (by omega) nq
  have cell0 := cell 0 (by decide)
  rw [u64_add_0] at cell0
  have headK : u3.readU64 (t.stackSp - 8) = mkt :=
    (cell_eq belowAU3 (c := t.stackSp - 8) (by omega) (by omega) nq).trans r3
  have hnK : nK = 33 := UInt64.toNat_inj.mp (hK.trans (by decide))
  have hnIK : nIK = 65 := UInt64.toNat_inj.mp (hIK.trans (by decide))
  subst hnK
  subst hnIK
  have ck : Ctx sR3 u3 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
      (legPtrAt (AccountView.dataPtr kp) 0) wD1Val (bumped wM1Val)
      (PortfolioHeader.read u3 (AccountView.dataPtr kp)) (Leg.read u3 (legPtrAt (AccountView.dataPtr kp) 0)) :=
    ⟨cr3.rd, cr3.rm, rfl, rfl, cr3.w⟩
  have hCrL := cr3.rl
  have hCrH := cr3.rh
  have factsK := liveFacts ck fK.vl (pid := u3.readU64 (freshSetupState mkt pid 0 0 t).stackSp)
    (slot := 100) (by
      rw [cell0, r0]
      exact ownK) szK rfl
    (by
      rw [hCrL]
      decide)
    (by
      rw [hCrL]
      decide) (by rw [hCrL])
    (by
      rw [hCrL]
      decide)
    (by
      rw [hCrL]
      decide) (by decide)
    (by
      rw [hCrL]
      decide)
    (by
      rw [hCrL, hCrH]
      decide)
  let suppliedK := suppliedOf mkt hMktNz factsK ((cell 16 (by decide)).trans r2)
    ((cell 8 (by decide)).trans r1) headK (mkeyK.trans (congrArg Leg.market hCrL).symm)
  obtain ⟨u4, imRun, c4⟩ := requirePortfolioIm_single_exists pf7 (by decide) _ 100 ck nz (room3.mono (by omega))
    (fun j hj ne => by
      rw [Ctx.other_leg pf7 (by decide) hj (Ne.symm ne) ck, kleg j hj]
      decide)
    (by
      rw [hCrL]
      decide)
    (by
      rw [hCrL]
      decide) (by rw [hCrL]) (by rw [hCrL])
    (by
      rw [hCrL]
      decide) suppliedK
    (by
      have : Market.read u3 (AccountView.dataPtr suppliedK.market) = bumped wM1Val := ck.rm
      rw [this, hCrL]
      decide)
    (by
      rw [hCrH]
      decide)
    (by
      rw [hCrH]
      decide)
  have cT0 : Ctx sR3 sR3 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) 0) wD1Val wM1Val wA1Val wAL1Val :=
    ⟨cr.rd, cr.rm, cr.rh, cr.rl, MemStackOr.refl _ _⟩
  have cT := Ctx.foreign qf.swap (by decide) (by decide) c4 cT0
  have roomU4 : StackRoom u4 640 :=
    (TypedLiqMode1.requirePortfolioIm_stack _ _ _ (room3.mono (by omega)) imRun).2.room_after (room3.mono (by omega))
  obtain ⟨sPost, debRun, hFree, cDeb⟩ := tx1_debit_alice_ok pf cT (roomU4.mono (by omega))
  have hW3 := quadL qf (by decide) (op17_wall_of_ctx fT cr)
  obtain ⟨cu1, cu2⟩ := nextC sR3 hW3
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := kpGuards sR3 hW3 ckr.rh
  refine ⟨t, sPost, settle, ct, ?_, cDeb.rd, cDeb.rm, cDeb.rh, cDeb.rl, fun j hj ne => ?_,
    (hW3.trans_same (quadR qf (by decide) (op17_wall_of_ctx fK c4))).trans_same
      (quadL qf (by decide) (op17_wall_of_ctx fT cDeb))⟩
  · unfold tx1PostSettle
    refine bind_step setup (bind_step fresh ?_)
    unfold TypedLiqPhases.liqPostFresh
    refine bind_step (checkedAdd64_succeeds 0 60 sB (by decide))
      (bind_step (checkedAdd64_succeeds 60 0 sB (by decide))
      (bind_step (guard (by decide)) (bind_step (guard (by decide))
      (bind_step (fieldRun Market.markPrice cb.rm) (bind_step effRun (bind_step notRun
      (bind_step (fieldRun Market.liqFeeBps cv.rm) (bind_step (by
        simp only [mulDiv64, show wM1Val.liqFeeBps = 0 from rfl, show (BPS_DEN != 0) = true from rfl,
          Bool.or_true, beq_self_eq_true, ↓reduceIte, SolanaM.require]
        rfl) ?_))))))))
    simp only [show ((600000 : UInt64) > 0) from by decide, ↓reduceIte]
    refine bind_step (fieldRun Market.minMm cv.rm) (bind_step (fieldRun Market.mmBps cv.rm)
      (bind_step (fieldRun Market.oiLong cv.rm (action := loadU64 _ _))
      (bind_step (fieldRun Market.rawBasisLong cv.rm (action := loadU64 _ _))
      (bind_step hEffRem (bind_step hCapRem (bind_step hMmRem
      (bind_step (checkedAdd64_succeeds 60 0 sR3 (by decide)) (bind_step (guard (by decide)) ?_))))))))
    unfold TypedLiqPhases.liqFeeThen TypedLiqPhases.liqTail TypedLiqPhases.mode1Rest
    simp only [beq_self_eq_true, ↓reduceIte]
    refine bind_step (guard (by decide)) (bind_step (guard (by decide)) (bind_step cu1 (bind_step cu2
      (bind_step g1 (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6
      (bind_step g7 (bind_step g8 (bind_step (fieldRun Market.oiLong cr.rm) (bind_step (guard (by decide))
      (bind_step alloc (bind_step (fieldRun Leg.side c1.rl) (bind_step (guard (by decide))
      (bind_step settleK (bind_step credit (bind_step imRun (bind_step debRun hFree))))))))))))))))))))
  · exact ((Ctx.other_leg pf (by decide) hj (Ne.symm ne) cDeb).trans
      ((foreign_leg qf.swap (by decide) hj (op17_wall_of_ctx fK c4)).trans
        (Ctx.other_leg pf (by decide) hj (Ne.symm ne) cr))).trans (legs j hj ne)

end Percolator.Verify.TypedLiqSameMktWitnessTx1Tail

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessTx1Tail."
