import Percolator.Verify.AbstractOpenStepRefreshClaim
import LeanSVM.Verify.Hygiene

/-!
  `Percolator.Verify.AbstractOpenStepClearTx` — Step-indexed equity and open-portfolio
  delta for `handleClearDeadLeg`, plus shared market-frame equity helpers.
-/

namespace Percolator.Verify.AbstractOpenStepClearTx
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractOpenOwnerBase Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.AbstractLiqMode1Helpers2
open Percolator.Verify.AbstractOpenStepFrames Percolator.Verify.AbstractOpenStepReadback
open Percolator.Verify.AbstractOpenStepMatcherLoop Percolator.Verify.AbstractOpenStepDmpHelpers
open Percolator.Verify.AbstractOpenStepRefreshClaim

theorem mkt_eq_equity {d m p j : Ptr} {fs : List FieldSpan} {s t : SvmState} (pf : PFrame d m p)
    (hj : j.toNat < 8) (hFit : ∀ f ∈ fs, f.off.toNat + f.size.toNat ≤ Market.size.toNat)
    (hM : MemStackOr s t (inFieldSpans m fs)) :
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    (∀ k : UInt64, k.toNat < 8 → Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k)) ∧
    portfolioEquityState t p = portfolioEquityState s p ∧ legEquityState t p j = legEquityState s p j :=
  equity_eq_of_memStackOr pf.vp hj hM fun _ hx hIn =>
    not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm hFit hIn)

private theorem closeSide_cond {m oiOff rawOff adlOff rawB : Ptr} {w : Bool} {s t : SvmState}
    (hRm : StackRoom s 16) (h : closeSingleLegSide m oiOff rawOff adlOff rawB w s = .ok () t) :
    w = true ∨ s.readU64 (m + oiOff) = 0 ∨
      (if s.readU64 (m + rawOff) = 0 then 0
        else if s.readU64 (m + oiOff) ≥ s.readU64 (m + rawOff) then rawB.toNat
        else rawB.toNat * (s.readU64 (m + oiOff)).toNat / (s.readU64 (m + rawOff)).toNat) = 0 := by
  unfold closeSingleLegSide at h
  cases w
  · simp only [Bool.not_false, ↓reduceIte] at h
    obtain ⟨_, _, hLd1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hLd1
    obtain ⟨_, _, hLd2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hLd2
    obtain ⟨cap, sCap, hCap, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hCapVal, _⟩ := legCloseCap_spec (hRm.mono (by decide)) hCap
    rcases (Bool.or_eq_true _ _).mp (SvmPeel.bind_require_ok h).1 with h0 | hC
    · exact Or.inr (Or.inl (beq_iff_eq.mp h0))
    · rw [beq_iff_eq.mp hC, UInt64.toNat_zero] at hCapVal
      exact Or.inr (Or.inr hCapVal.symm)
  · exact Or.inl rfl

private def clearTail (m p slotIdx rawB slot : Ptr) (side st : UInt8) : SolanaM Unit := do
  if side == SIDE_LONG then
    closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB (st == STATUS_WINDDOWN)
  else
    closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB (st == STATUS_WINDDOWN)
  Leg.set_side (legPtrAt p slotIdx) SIDE_FLAT
  Leg.set_rawBasis (legPtrAt p slotIdx) 0
  let _ ← Market.sub_activeLegs m 1
  syncLegMargins m p slotIdx slot
  freeLegIfEmpty p slotIdx

private theorem clear_tail_equity {d m p slotIdx rawB slot : Ptr} {side st : UInt8} {beforeClose post : SvmState}
    (pf : PFrame d m p) (hi : slotIdx.toNat < 8) (hRmClose : StackRoom beforeClose 1600)
    (hTail : clearTail m p slotIdx rawB slot side st beforeClose = .ok () post) :
    (st = STATUS_WINDDOWN ∨
      (let oi := if side = SIDE_LONG then (Market.read beforeClose m).oiLong else (Market.read beforeClose m).oiShort
       let raw := if side = SIDE_LONG then (Market.read beforeClose m).rawBasisLong
                  else (Market.read beforeClose m).rawBasisShort
       oi = 0 ∨ (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat) = 0)) ∧
    portfolioEquityState post p = portfolioEquityState beforeClose p ∧
    legEquityState post p slotIdx = legEquityState beforeClose p slotIdx ∧
    (InactiveLegsZeroPnl beforeClose p → InactiveLegsZeroPnl post p) := by
  unfold clearTail at hTail
  obtain ⟨_, beforeFlat, hClose, hTail⟩ := KernelSpecs.do_if_val_jp_ok hTail
  obtain ⟨_, afterSide, hSide, hTail⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨_, beforeCnt, hRaw, hTail⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨_, afterCnt, hCnt, hTail⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨_, synced, hSync, hFree⟩ := (bind_ok_iff ..).mp hTail
  have hCloseFr := closeSingleLegSide_frame pf (side == SIDE_LONG) rawB (st == STATUS_WINDDOWN)
    (hRmClose.mono (by omega)) hClose
  have hRmSync : StackRoom afterCnt 160 := StackRoom.of_sp_eq (hCloseFr.2.room_after (need := 160)
    (hRmClose.mono (by omega))) (by
    rw [(subU64At_ok_iff ..).mp hCnt |>.2.2.2, (storeU64_ok_iff ..).mp hRaw, (storeU8_ok_iff ..).mp hSide]
    rfl)
  have hECl := mkt_eq_equity pf hi (by decide) hCloseFr.1
  have hEFl := leg_set_flat_zero_pres pf.vp hi hSide hRaw
  have hECnt := mkt_eq_equity pf hi (by decide)
    (subU64_mem pf.vm (by decide : Market.activeLegsOff.toNat + 8 ≤ Market.size.toNat) hCnt)
  have hESync := syncLegMargins_equity pf hi (hRmSync.mono (by omega)) hSync
  have hEFree := freeLegIfEmpty_equity pf hi hFree
  have hGate : st = STATUS_WINDDOWN ∨
      (let oi := if side = SIDE_LONG then (Market.read beforeClose m).oiLong else (Market.read beforeClose m).oiShort
       let raw := if side = SIDE_LONG then (Market.read beforeClose m).rawBasisLong
                  else (Market.read beforeClose m).rawBasisShort
       oi = 0 ∨ (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat) = 0) := by
    by_cases hL : side = SIDE_LONG
    · simp only [hL, beq_self_eq_true, ↓reduceIte] at hClose ⊢
      exact (closeSide_cond (hRmClose.mono (by omega)) hClose).imp beq_iff_eq.mp id
    · simp only [hL, beq_false_of_ne hL, ↓reduceIte, Bool.false_eq_true] at hClose ⊢
      exact (closeSide_cond (hRmClose.mono (by omega)) hClose).imp beq_iff_eq.mp id
  refine ⟨hGate, by rw [hEFree.1, hESync.1, hECnt.2.2.1, hEFl.1, hECl.2.2.1],
    by rw [hEFree.2.1, hESync.2.1, hECnt.2.2.2, hEFl.2.1 slotIdx hi, hECl.2.2.2], fun hc => ?_⟩
  have hC2 : InactiveLegsZeroPnl afterCnt p := (hEFl.2.2 (hc.of_legs_eq hECl.2.1)).of_legs_eq hECnt.2.1
  obtain ⟨_, _, _, _, cSync, _⟩ := syncLegMargins_spec pf hi slot afterCnt synced rfl rfl rfl rfl
    (hRmSync.mono (by omega)) hSync
  exact freeLegIfEmpty_preserves_clean pf hi hFree (inactiveZero_of_single_slot hESync.2.2.2.2.2.2.2.2
    (fun ha => hESync.2.2.2.1 ▸ hC2.1 slotIdx hi ((congrArg Leg.active cSync.rl).symm.trans ha))
    (fun ha hr => (congrArg Leg.side cSync.rl).trans
      (hC2.2 slotIdx hi (fun h => ha ((congrArg Leg.active cSync.rl).trans h))
        ((congrArg Leg.rawBasis cSync.rl).symm.trans hr))) hC2)

private theorem clear_fresh_tail {d m p mktView pfl progId sf slotIdx rawB slot : Ptr} {side st : UInt8}
    {settled post : SvmState} (pf : PFrame d m p) (hi : slotIdx.toNat < 8) (hRmS : StackRoom settled 1900)
    (h : (do
      if sf > 0 then
        let n ← Input.numAccounts ACC_MEM_LO
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mktView
        let tc := if n > 3 then n - 3 else 0
        let ts ← if tc > 0 then AccountView.nextCursor pfl else pure (0 : UInt64)
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 ts
        storeU64 freshCtx 32 tc
        checkAllLegsFreshLoop p freshCtx slot 0 false
      clearTail m p slotIdx rawB slot side st) settled = .ok () post) :
    ∃ beforeClose, MemStackOr settled beforeClose (fun _ => False) ∧
      ((st = STATUS_WINDDOWN ∨
        (let oi := if side = SIDE_LONG then (Market.read beforeClose m).oiLong
                   else (Market.read beforeClose m).oiShort
         let raw := if side = SIDE_LONG then (Market.read beforeClose m).rawBasisLong
                    else (Market.read beforeClose m).rawBasisShort
         oi = 0 ∨ (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat) = 0)) ∧
      portfolioEquityState post p = portfolioEquityState beforeClose p ∧
      legEquityState post p slotIdx = legEquityState beforeClose p slotIdx ∧
      (InactiveLegsZeroPnl beforeClose p → InactiveLegsZeroPnl post p)) := by
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have ⟨hLowS, hHighS⟩ := hRmS
    svm_symexec h 3
    obtain ⟨ts, sTs, hTs, hRest⟩ := KernelSpecs.do_if_val_jp_ok h
    have hTsEq : sTs = settled₂ := by
      by_cases hgt : (if settled.readU64 ACC_MEM_LO > 3 then settled.readU64 ACC_MEM_LO - 3 else 0) > 0
      · simp only [hgt, ↓reduceIte] at hTs
        exact ((nextCursor_ok_iff _ _ _ _).mp hTs).1
      · simp only [hgt, ↓reduceIte] at hTs
        exact ((pure_ok_iff ..).mp hTs).2
    subst sTs
    have hRmTs : StackRoom settled₂ 1850 := hstack.room_after (need := 1850) (hRmS.mono (by omega))
    have ⟨hLoT, hHiT⟩ := hRmTs
    have hMemTs : MemStackOr settled settled₂ (fun _ => False) := by svm_frame_close
    clear hstack hframe
    svm_symexec hRest 6
    obtain ⟨_, beforeClose, hFr, hRest⟩ := (bind_ok_iff ..).mp hRest
    have hRmFr : StackRoom _ 192 := hstack.room_after (need := 192) (hRmTs.mono (by omega))
    obtain ⟨hFrF, _⟩ := AbstractTradeAndLiqSpecs.freshLoop_frame (portfolio_frame pf.vp) freshCtx slot 0 false hRmFr hFr
    have hMemRest : MemStackOr settled₂ settled₂₆ (fun _ => False) := by svm_frame_close
    exact ⟨beforeClose, (hMemTs.trans_same hMemRest).trans_same
        ((AccountFrameAuto.StepFrame.iff_symFrame.mp hFrF).1.to_memStackOr hRmFr.2),
      clear_tail_equity pf hi ((hstack.trans (AccountFrameAuto.StepFrame.iff_symFrame.mp hFrF).2).room_after
        (need := 1600) (hRmTs.mono (by decide))) hRest⟩
  · exact ⟨settled, MemStackOr.refl _ _, clear_tail_equity pf hi (hRmS.mono (by omega)) h⟩

section
attribute [local irreducible] MarkSettleEquityRule

theorem handleClearDeadLeg_step_equity
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState} {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after : ChainAcct, (commitTx c metas signers post).accts pKey = some after ∧
      (after = pre ∨
        ∃ (hM3 : 3 ≤ metas.length) (i : Nat) (_ : i < 8) (sf : UInt64),
          pKey = (metas.get ⟨2, by omega⟩).key ∧
          let mkt := mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)
          sf.toNat ≤ markLossNat mkt (legOf pre i) ∧
          (mkt.status = STATUS_WINDDOWN ∨
            (let oi := if (legOf pre i).side = SIDE_LONG then mkt.oiLong else mkt.oiShort
             let raw := if (legOf pre i).side = SIDE_LONG then mkt.rawBasisLong else mkt.rawBasisShort
             oi = 0 ∨ (if raw = 0 then 0 else if oi ≥ raw then (legOf pre i).rawBasis.toNat
               else (legOf pre i).rawBasis.toNat * oi.toNat / raw.toNat) = 0)) ∧
          MarkSettleEquityRule mkt (legOf pre i) sf (portfolioEquity pre) (portfolioEquity after) ∧
          MarkSettleEquityRule mkt (legOf pre i) sf (legEquity pre i) (legEquity after i) ∧
          (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after)) := by
  obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  by_cases hTgt : pKey = u.b.key 2
  · obtain ⟨after, hLk, _, hMktPre, hEqPre, hLegsPre, hLegEqPre, hCleanPre,
      hEqPost, hLegEqPost, hCleanPost⟩ := dmp_target_readback u cert lookup hTgt
    have hRun := run
    unfold handleClearDeadLeg at hRun
    obtain ⟨⟨dex, mkt, pfl, _, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp hRun
    dsimp only at h
    obtain ⟨_, s1, check, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s2, md, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s3, pd, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨u', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix cpi bounds parse check md pd
    have pf := u'.pf
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
      (k := 2048) (by decide)
    svm_symexec h
    obtain ⟨_, clockPost, clock, h⟩ := (bind_ok_iff ..).mp h
    have clockFrame := (o13_clock (room.mono (by omega)) clock).1
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨slotIdx, afterFind, hFind, h⟩ := (bind_ok_iff ..).mp h
    have hAfterEq : afterFind = clockPost := (findLegLoop_spec (h := hFind)).1
    subst afterFind
    obtain ⟨hIdxLtB, h⟩ := SvmPeel.bind_require_ok h
    have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxLtB)
    have hAct := (findLegLoop_spec (h := hFind)).2.active (of_decide_eq_true hIdxLtB)
    have hRm := (o13_clock (room.mono (by omega)) clock).2.room_after (need := 2000) (room.mono (by omega))
    svm_symexec h 8
    obtain ⟨sf, settled, hSettle, h⟩ := (bind_ok_iff ..).mp h
    have hSEq := settleAndRefreshLeg_equity pf hi (hRm.mono (by omega)) hSettle
    have hSAct : (Leg.read settled (legPtrAt (u'.b.dataPtr 2) slotIdx)).active ≠ 0 := by
      obtain ⟨hLoss, hWin⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge
        (u'.b.dataPtr 0) (u'.b.dataPtr 1) (u'.b.dataPtr 2) slotIdx true
      obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, _, _, _, move, _⟩, _⟩ :=
        settleAndRefreshLeg_core pf hi _ true clockPost settled sf
          rfl rfl rfl rfl (hRm.mono (by omega)) hLoss hWin hSettle
      have ids := move.identity
      simp only [Prod.mk.injEq] at ids
      rw [(congrArg Leg.active ctx.rl).trans ids.2.2]
      exact hAct
    obtain ⟨beforeClose, hMemFr, hGateRaw, hEqAfter, hLegAfter, hCleanAfter⟩ := clear_fresh_tail pf hi
      ((AbstractLiqMode1Base.settle_keeps pf hi _ true (hRm.mono (by omega)) hSettle).2.room_after
        (need := 1900) (hRm.mono (by omega))) h
    have hEFr := equity_eq_of_memStackOr pf.vp hi hMemFr (fun _ _ b => b)
    have hClockToPre : MemStackOr u.b.sPre clockPost (fun _ => False) :=
      (show MemStackOr u.b.sPre (u.b.sPreCpi cpi) (fun _ => False) from fun x _ =>
        congrFun (serializeTxWithCpi_mem c metas signers ix w.progId cpi) x).trans_same clockFrame
    have hClockP := equity_eq_of_memStackOr pf.vp hi hClockToPre (fun _ _ b => b)
    have hClockM := Market.read_eq_of_memStackOr pf.vm hClockToPre (fun _ _ b => b)
    have hU2 : u'.b.dataPtr 2 = u.b.dataPtr 2 := rfl
    have hU1 : u'.b.dataPtr 1 = u.b.dataPtr 1 := rfl
    have hIdxOf : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
    have hMktEq : Market.read clockPost (u'.b.dataPtr 1) = mktOf (u.b.acct 1) :=
      (hClockM.trans (congrArg (Market.read u.b.sPre) hU1)).trans hMktPre.symm
    have hLegEq : Leg.read clockPost (legPtrAt (u'.b.dataPtr 2) slotIdx) = legOf pre slotIdx.toNat := by
      rw [hLegsPre slotIdx.toNat hi, hIdxOf, ← hU2, hClockP.2.1 slotIdx hi]
    have hGate : (mktOf (u.b.acct 1)).status = STATUS_WINDDOWN ∨
        (let mkt := mktOf (u.b.acct 1)
         let oi := if (legOf pre slotIdx.toNat).side = SIDE_LONG then mkt.oiLong else mkt.oiShort
         let raw := if (legOf pre slotIdx.toNat).side = SIDE_LONG then mkt.rawBasisLong else mkt.rawBasisShort
         oi = 0 ∨ (if raw = 0 then 0 else if oi ≥ raw then (legOf pre slotIdx.toNat).rawBasis.toNat
           else (legOf pre slotIdx.toNat).rawBasis.toNat * oi.toNat / raw.toNat) = 0) := by
      rw [← hMktEq, ← hLegEq]
      rcases hGateRaw with hWd | hOi
      · refine Or.inl ?_
        have hStPre : (Market.read u.b.sPre (u.b.dataPtr 1)).status =
            (u.b.sPreCpi cpi).readU8 (u'.b.dataPtr 1 + Market.statusOff) :=
          (congrFun (serializeTxWithCpi_mem c metas signers ix w.progId cpi) _).symm
        rw [hClockM, hU1, hStPre]
        exact hWd
      · rw [Market.read_eq_of_memStackOr pf.vm hMemFr (fun _ _ b => b), hSEq.2.2.2.2.1.1,
          hSEq.2.2.2.2.1.2.1, hSEq.2.2.2.2.1.2.2.1, hSEq.2.2.2.2.1.2.2.2.1] at hOi
        exact Or.inr hOi
    obtain ⟨sf', hSfLe, hF1, hF2⟩ := markSettle_clamp_sf
      (markSettle_rw hMktEq hLegEq (hClockP.2.2.1.trans (hU2 ▸ hEqPre.symm))
        ((hEFr.2.2.1.symm.trans hEqAfter.symm).trans (hU2 ▸ hEqPost.symm)) hSEq.1)
      (markSettle_rw hMktEq hLegEq (by rw [hClockP.2.2.2, hU2, ← hIdxOf, ← hLegEqPre slotIdx.toNat hi])
        (by rw [← hEFr.2.2.2, ← hLegAfter, hU2, ← hIdxOf, ← hLegEqPost slotIdx.toNat hi]) hSEq.2.1)
    have hCleanAll : InactiveLegsZeroPnl clockPost (u'.b.dataPtr 2) → InactiveLegsZeroPnl post (u'.b.dataPtr 2) :=
      fun hc => hCleanAfter ((inactiveZero_of_single_slot hSEq.2.2.2.2.2.2.2 (fun ha => absurd ha hSAct)
        (fun _ hr => hSEq.2.2.2.2.2.1 ▸ hc.2 slotIdx hi hAct (hSEq.2.2.2.2.2.2.1 ▸ hr)) hc).of_legs_eq hEFr.2.1)
    exact ⟨after, hLk, Or.inr ⟨u.b.hLen, slotIdx.toNat, hi, sf', hTgt, hSfLe, hGate, hF1, hF2,
      fun hc => hCleanPost.mpr (hU2 ▸ hCleanAll ((hCleanPre.mp hc).of_legs_eq (hU2 ▸ hClockP.2.1)))⟩⟩
  · exact ⟨pre, dmp_non_target_stutter u cert hOpen lookup hTgt, Or.inl rfl⟩
end

end Percolator.Verify.AbstractOpenStepClearTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepClearTx."
