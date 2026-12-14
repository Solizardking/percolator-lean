/-
  Percolator.Verify.TypedClearDeadLegFreshLoop
  Helper lemmas for Issue #160: exact `Op13FreshCtx` stack layout built by `handleClearDeadLeg`
  on `sf > 0`, live-market verification readback from `verifyLegMktFresh`, and per-leg
  `checkAllLegsFreshLoop` extraction.
-/
import Percolator.Verify.TypedTradeWire1
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace Percolator.Verify.TypedClearDeadLegFresh

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedTradeAndLiqSpecs

/-- Exact `FreshCtx` stack layout constructed by `handleClearDeadLeg` on the `sf > 0` branch:
    `mktArr` holds `[mkt]` (length `1`), `progId` is the Core program ID pointer, and
    `trailStart`/`trailCnt` reference the trailing accounts after `pfl`. -/
structure Op13FreshCtx (s : SvmState) (freshCtx mktArr progId mkt ts tc : Ptr) : Prop where
  nonZero    : freshCtx ≠ 0
  progIdEq   : s.readU64 (freshCtx + 0) = progId
  mktArrEq   : s.readU64 (freshCtx + 8) = mktArr
  nArrEq     : s.readU64 (freshCtx + 16) = 1
  trailStart : s.readU64 (freshCtx + 24) = ts
  trailCnt   : s.readU64 (freshCtx + 32) = tc
  mkt0Eq     : s.readU64 (mktArr + 0) = mkt
  belowFresh : s.stackSp.toNat ≤ freshCtx.toNat
  freshFits  : freshCtx.toNat + 40 < 2 ^ 64
  belowArr   : s.stackSp.toNat ≤ mktArr.toNat
  arrFits    : mktArr.toNat + 8 < 2 ^ 64

/-- Live market verification witness produced by `verifyLegMktFresh fData lp freshCtx curSlot false`:
    the leg's market key matches either the primary `mkt` or a canonical trailing market account in
    `ts[0..tc)`, owned by `progId`, sized `Market.size`, with `MAGIC_MARKET`, and passes
    `verifyLegFreshAgainstMkt` (live `entryK = kSide` + post-oracle + `cachedMm`, or live bankruptcy). -/
def Op13LiveMarketCheck (s : SvmState) (fData lp progId mkt ts tc curSlot : Ptr) : Prop :=
  ∃ mFound : AccountView,
    mFound ≠ 0 ∧
    accKey s mFound = (Leg.read s lp).market ∧
    (mFound = mkt ∨
      (0 < tc.toNat ∧
        findMktInTrailLoop ts (lp + Leg.marketOff) tc s = .ok mFound s ∧
        s.mem mFound = ABI.nonDupMarker)) ∧
    accOwner s mFound = readPubkey s progId ∧
    s.readU64 (mFound + ABI.accDataLenOffset) = Market.size ∧
    (Market.read s (AccountView.dataPtr mFound)).magic = MAGIC_MARKET ∧
    ∃ sDone : SvmState,
      verifyLegFreshAgainstMkt fData lp mFound progId curSlot false s = .ok () sDone

/-- Per-leg live market freshness predicate at portfolio snapshot `s`:
    `verifyLegMktFresh` succeeds on a state `sCheck` agreeing with `s` on all account memory and
    yields `Op13LiveMarketCheck`. -/
def Op13LegMktFresh (s : SvmState) (fData freshCtx progId mkt ts tc curSlot j : Ptr) : Prop :=
  let lp := legPtrAt fData j
  ∃ sCheck sAfter : SvmState,
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sCheck.mem x = s.mem x) ∧
    Leg.read sCheck lp = Leg.read s lp ∧
    verifyLegMktFresh fData lp freshCtx curSlot false sCheck = .ok () sAfter ∧
    Op13LiveMarketCheck sCheck fData lp progId mkt ts tc curSlot

theorem Op13FreshCtx.preserve {s t : SvmState} {freshCtx mktArr progId mkt ts tc : Ptr} {k : Nat}
    (hCtx : Op13FreshCtx s freshCtx mktArr progId mkt ts tc)
    (hFrame : AccountFrameAuto.StepFrame (fun _ => False) k s t) :
    Op13FreshCtx t freshCtx mktArr progId mkt ts tc := by
  have hAbove (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) : t.mem x = s.mem x :=
    hFrame.mem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)
  have hRd {base off : Ptr} {sz : Nat} (hLo : s.stackSp.toNat ≤ base.toNat) (hFit : base.toNat + sz < 2 ^ 64)
      (hOff : off.toNat + 8 ≤ sz) : t.readU64 (base + off) = s.readU64 (base + off) := by
    have hAdd := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => hAbove x ?_
    unfold inSpan at hx
    omega
  exact
    ⟨hCtx.nonZero, (hRd hCtx.belowFresh hCtx.freshFits (by decide)).trans hCtx.progIdEq,
      (hRd hCtx.belowFresh hCtx.freshFits (by decide)).trans hCtx.mktArrEq,
      (hRd hCtx.belowFresh hCtx.freshFits (by decide)).trans hCtx.nArrEq,
      (hRd hCtx.belowFresh hCtx.freshFits (by decide)).trans hCtx.trailStart,
      (hRd hCtx.belowFresh hCtx.freshFits (by decide)).trans hCtx.trailCnt,
      (hRd hCtx.belowArr hCtx.arrFits (by decide)).trans hCtx.mkt0Eq,
      Nat.le_trans hFrame.spLe hCtx.belowFresh, hCtx.freshFits,
      Nat.le_trans hFrame.spLe hCtx.belowArr, hCtx.arrFits⟩

private theorem findMktInArrLoop_one {s : SvmState} {mktArr mkt lpKey res : Ptr}
    (hM0 : s.readU64 (mktArr + 0) = mkt)
    (hRun : findMktInArrLoop mktArr lpKey 0 1 s = .ok res s) :
    (res = mkt ∧ accKey s mkt = readPubkey s lpKey) ∨ res = 0 := by
  rw [findMktInArrLoop, dite_eq_left (by decide : (0 : UInt64) < 1)] at hRun
  have hLoad : loadU64 mktArr ((0 : UInt64) * 8) s = .ok mkt s := by
    change SvmStep.ok (s.readU64 (mktArr + 0)) s = .ok mkt s
    rw [hM0]
  obtain ⟨m, s1, hL, hRest⟩ := (bind_ok_iff ..).mp hRun
  cases hL.symm.trans hLoad
  obtain ⟨eqb, s2, hEq, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hEqB, hS2⟩ := (pubkeyEq_ok_iff ..).mp hEq
  subst eqb
  subst s2
  by_cases hKey : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey
  · simp only [hKey, decide_true, ↓reduceIte, pure_ok_iff] at hRest
    exact Or.inl ⟨hRest.1, hKey⟩
  · simp only [hKey, decide_false, Bool.false_eq_true, ↓reduceIte] at hRest
    rw [findMktInArrLoop, dite_eq_right (by decide : ¬ ((0 : UInt64) + 1 < 1))] at hRest
    exact Or.inr (pure_ok_iff .. |>.mp hRest).1

private theorem verifyLegFreshAgainstMkt_hdr {fData lp mFound progId curSlot : Ptr} {s sDone : SvmState}
    (h : verifyLegFreshAgainstMkt fData lp mFound progId curSlot false s = .ok () sDone) :
    accOwner s mFound = readPubkey s progId ∧
    s.readU64 (mFound + ABI.accDataLenOffset) = Market.size ∧
    (Market.read s (AccountView.dataPtr mFound)).magic = MAGIC_MARKET := by
  unfold verifyLegFreshAgainstMkt at h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hOwn, hS1⟩ := (requireKeyEq_ok_iff ..).mp h1
  subst s1
  obtain ⟨len, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  have h2' := SvmStep.ok.inj h2
  have hLenVal : len = s.readU64 (mFound + ABI.accDataLenOffset) := h2'.1.symm
  have hS2 : s2 = s := h2'.2.symm
  subst len
  subst s2
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hLen, hS3⟩ := (require_ok_iff ..).mp h3
  subst s3
  obtain ⟨mag, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  have h4' := SvmStep.ok.inj h4
  have hMagVal : mag = (Market.read s (AccountView.dataPtr mFound)).magic := h4'.1.symm
  have hS4 : s4 = s := h4'.2.symm
  subst mag
  subst s4
  obtain ⟨_, s5, h5, _⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hMag, _⟩ := (require_ok_iff ..).mp h5
  exact ⟨hOwn, beq_iff_eq.mp hLen, beq_iff_eq.mp hMag⟩

private theorem verifyLegMktFresh_stepFrame {fData lp freshCtx curSlot : Ptr} {s sAfter : SvmState}
    (hRoom : StackRoom s 24)
    (hRun : verifyLegMktFresh fData lp freshCtx curSlot false s = .ok () sAfter) :
    AccountFrameAuto.StepFrame (fun _ => False) 24 s sAfter := by
  unfold verifyLegMktFresh verifyLegFreshAgainstMkt at hRun
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false] at hRun
  svm_symexec +split hRun using [findMktInArrLoop_pure, findMktInTrailLoop_readback, effQtyCeil,
    Specs.margin_frame, Specs.ceilSat_frame]
  all_goals
    subst_vars
    first | svm_step_compose | exact .refl _ _ _

private theorem verifyLegMktFresh_op13_live {fData lp freshCtx mktArr progId mkt ts tc curSlot : Ptr}
    {s sAfter : SvmState}
    (hCtx : Op13FreshCtx s freshCtx mktArr progId mkt ts tc)
    (hRoom : StackRoom s 24)
    (hRun : verifyLegMktFresh fData lp freshCtx curSlot false s = .ok () sAfter) :
    AccountFrameAuto.StepFrame (fun _ => False) 24 s sAfter ∧
    Op13LiveMarketCheck s fData lp progId mkt ts tc curSlot := by
  have hFrame := verifyLegMktFresh_stepFrame hRoom hRun
  unfold verifyLegMktFresh FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr
    FreshCtx.get_trailStart FreshCtx.get_trailCnt at hRun
  svm_peel_all hRun
  rw [hCtx.progIdEq, hCtx.mktArrEq, hCtx.nArrEq, hCtx.trailStart, hCtx.trailCnt] at hRun
  simp only [show (1 : UInt64) > 0 by decide, ↓reduceIte] at hRun
  obtain ⟨m1, s1, hArr, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hS1 : s1 = s := findMktInArrLoop_pure mktArr (lp + Leg.marketOff) 0 1 s m1 s1 hArr
  subst s1
  have hArrRes := findMktInArrLoop_one hCtx.mkt0Eq hArr
  have hTrail (hTrailRun : (if tc > 0 then do
        let mFound ← findMktInTrailLoop ts (lp + Leg.marketOff) tc
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        verifyLegFreshAgainstMkt fData lp mFound progId curSlot false
      else do
        let mFound ← pure 0
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        verifyLegFreshAgainstMkt fData lp mFound progId curSlot false) s = .ok () sAfter) :
      Op13LiveMarketCheck s fData lp progId mkt ts tc curSlot := by
    by_cases htc : tc > 0
    · simp only [htc, ↓reduceIte] at hTrailRun
      obtain ⟨mFound, s2, hFind, hTail⟩ := (bind_ok_iff ..).mp hTrailRun
      obtain ⟨hS2, hTr⟩ := findMktInTrailLoop_readback hFind
      subst s2
      obtain ⟨_, s3, hNzReq, hVerify⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨hNzB, hS3⟩ := (require_ok_iff ..).mp hNzReq
      subst s3
      have hNz : mFound ≠ 0 := bne_iff_ne.mp hNzB
      obtain ⟨hTrKey, hTrNd⟩ := hTr hNz
      obtain ⟨hOwn, hLen, hMag⟩ := verifyLegFreshAgainstMkt_hdr hVerify
      exact ⟨mFound, hNz, hTrKey, Or.inr ⟨UInt64.lt_iff_toNat_lt.mp htc, hFind, hTrNd⟩,
        hOwn, hLen, hMag, sAfter, hVerify⟩
    · simp only [htc, ↓reduceIte] at hTrailRun
      have hFail := LeanSVM.Verify.bind_pure_ok hTrailRun
      obtain ⟨_, _, hNzReq, _⟩ := (bind_ok_iff ..).mp hFail
      exact absurd (require_ok_iff .. |>.mp hNzReq).1 (by decide)
  rcases hArrRes with ⟨hM1, hKey⟩ | hM1
  · subst m1
    by_cases hm0 : mkt = 0
    · rw [hm0] at hRun
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hRun
      exact ⟨hFrame, hTrail hRun⟩
    · simp only [bne_iff_ne, ne_eq, hm0, not_false_eq_true, ↓reduceIte] at hRun
      have hP := LeanSVM.Verify.bind_pure_ok hRun
      obtain ⟨_, s3, hNzReq, hVerify⟩ := (bind_ok_iff ..).mp hP
      obtain ⟨_, hS3⟩ := (require_ok_iff ..).mp hNzReq
      subst s3
      obtain ⟨hOwn, hLen, hMag⟩ := verifyLegFreshAgainstMkt_hdr hVerify
      exact ⟨hFrame, mkt, hm0, hKey, Or.inl rfl, hOwn, hLen, hMag, sAfter, hVerify⟩
  · subst m1
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hRun
    exact ⟨hFrame, hTrail hRun⟩

theorem checkAllLegsFreshLoop_op13_mkt {fData freshCtx mktArr progId mkt ts tc curSlot : Ptr}
    (hp : portfolioLayout.frame fData) (idx : UInt64) {s post : SvmState}
    (hCtx : Op13FreshCtx s freshCtx mktArr progId mkt ts tc)
    (hRoom : StackRoom s ((8 - idx.toNat) * 24))
    (hLoop : checkAllLegsFreshLoop fData freshCtx curSlot idx false s = .ok () post) :
    AccountFrameAuto.StepFrame (fun _ => False) ((8 - idx.toNat) * 24) s post ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt fData j)).active ≠ 0 →
      (Leg.read s (legPtrAt fData j)).side ≠ SIDE_FLAT →
      Op13LegMktFresh s fData freshCtx progId mkt ts tc curSlot j := by
  induction idx using checkAllLegsFreshLoop.induct fData generalizing s with
  | case1 idx hge =>
    rw [checkAllLegsFreshLoop, dite_eq_left hge] at hLoop
    obtain ⟨_, hP⟩ := (pure_ok_iff ..).mp hLoop
    subst post
    exact ⟨AccountFrameAuto.StepFrame.refl _ _ _, fun _ hj hj8 => absurd (ge8_of_ge hge) (by omega)⟩
  | case2 idx hlt ih =>
    have h8 := lt8_of_not_ge hlt
    have hs := succ_toNat h8
    have hFin {sMid : SvmState}
        (hMid : AccountFrameAuto.StepFrame (fun _ => False) 24 s sMid)
        (hNext : checkAllLegsFreshLoop fData freshCtx curSlot (idx + 1) false sMid = .ok () post)
        (hHere : (Leg.read s (legPtrAt fData idx)).active ≠ 0 →
          (Leg.read s (legPtrAt fData idx)).side ≠ SIDE_FLAT →
          Op13LegMktFresh s fData freshCtx progId mkt ts tc curSlot idx) :
        AccountFrameAuto.StepFrame (fun _ => False) ((8 - idx.toNat) * 24) s post ∧
        ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
          (Leg.read s (legPtrAt fData j)).active ≠ 0 →
          (Leg.read s (legPtrAt fData j)).side ≠ SIDE_FLAT →
          Op13LegMktFresh s fData freshCtx progId mkt ts tc curSlot j := by
      have hCtxM := hCtx.preserve hMid
      have hRoomM : StackRoom sMid ((8 - (idx + 1).toNat) * 24) :=
        hMid.stack.room_after (hRoom.mono (by omega))
      obtain ⟨hRest, hAll⟩ := ih hCtxM hRoomM hNext
      have hTot := (hMid.trans_same hRest).relax (k₂ := (8 - idx.toNat) * 24) (by omega)
      refine And.intro hTot (Specs.legRange_step
        (Q := fun j => (Leg.read s (legPtrAt fData j)).active ≠ 0 →
          (Leg.read s (legPtrAt fData j)).side ≠ SIDE_FLAT →
          Op13LegMktFresh s fData freshCtx progId mkt ts tc curSlot j)
        h8 hHere fun j hj hj8 hAct hSide => ?_)
      have hVal := portfolioLayout.slot_spanValid hp hj8
      have hAcc : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
        hMid.mem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hRoom.2 (Nat.le_trans (by decide) hx)), id⟩)
      have hLegEq : Leg.read sMid (legPtrAt fData j) = Leg.read s (legPtrAt fData j) :=
        Leg.read_eq_of_mem_agree hVal (hMid.accMemUnchanged (Nat.le_trans hRoom.2 hVal.1) (fun _ _ => id))
      obtain ⟨sChk, sAft, hChkAcc, hChkLeg, hV, hLive⟩ := hAll j hj hj8 (hLegEq ▸ hAct) (hLegEq ▸ hSide)
      exact ⟨sChk, sAft, fun x hx => (hChkAcc x hx).trans (hAcc x hx), hChkLeg.trans hLegEq, hV, hLive⟩
    rw [checkAllLegsFreshLoop, dite_eq_right hlt] at hLoop
    obtain ⟨act, s1, hActL, hLoop⟩ := (bind_ok_iff ..).mp hLoop
    have hActE := SvmStep.ok.inj hActL
    have hActV : act = (Leg.read s (legPtrAt fData idx)).active := hActE.1.symm
    have hS1 : s1 = s := hActE.2.symm
    subst act
    subst s1
    by_cases hAct0 : (Leg.read s (legPtrAt fData idx)).active = 0
    · simp only [hAct0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hLoop
      exact hFin (.refl _ _ _) hLoop fun hA => absurd hAct0 hA
    · simp only [bne_iff_ne, ne_eq, hAct0, not_false_eq_true, ↓reduceIte] at hLoop
      obtain ⟨sd, s2, hSdL, hLoop⟩ := (bind_ok_iff ..).mp hLoop
      have hSdE := SvmStep.ok.inj hSdL
      have hSdV : sd = (Leg.read s (legPtrAt fData idx)).side := hSdE.1.symm
      have hS2 : s2 = s := hSdE.2.symm
      subst sd
      subst s2
      by_cases hFlat : (Leg.read s (legPtrAt fData idx)).side = SIDE_FLAT
      · simp only [hFlat, Bool.false_eq_true, ↓reduceIte] at hLoop
        exact hFin (.refl _ _ _) hLoop fun _ hS => absurd hFlat hS
      · simp only [hFlat, not_false_eq_true, ↓reduceIte] at hLoop
        obtain ⟨rs, s3, hRsL, hLoop⟩ := (bind_ok_iff ..).mp hLoop
        have hRsE := SvmStep.ok.inj hRsL
        have hRsV : rs = (Leg.read s (legPtrAt fData idx)).lastRefreshSlot := hRsE.1.symm
        have hS3 : s3 = s := hRsE.2.symm
        subst rs
        subst s3
        obtain ⟨_, s4, hRsReq, hLoop⟩ := (bind_ok_iff ..).mp hLoop
        obtain ⟨_, hS4⟩ := (require_ok_iff ..).mp hRsReq
        subst s4
        simp only [Bool.false_eq_true, ↓reduceIte, hCtx.nonZero, not_false_eq_true] at hLoop
        obtain ⟨_, s5, hVer, hLoop⟩ := (bind_ok_iff ..).mp hLoop
        obtain ⟨hStep, hLive⟩ := verifyLegMktFresh_op13_live hCtx (hRoom.mono (by omega)) hVer
        exact hFin hStep hLoop fun _ _ => ⟨s, s5, fun _ _ => rfl, rfl, hVer, hLive⟩

end Percolator.Verify.TypedClearDeadLegFresh

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedClearDeadLegFresh."
