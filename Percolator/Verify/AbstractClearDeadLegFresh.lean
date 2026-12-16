/-
  Percolator.Verify.AbstractClearDeadLegFresh (Issue #160 / #25 fix, #171 Swap #10)
  Compiled Op 13 (`handleClearDeadLeg`) shortfall sibling-freshness & live-market verification.
-/
import Percolator.Verify.AbstractCoreMaintOps
set_option autoImplicit false
namespace Percolator.Verify.AbstractClearDeadLegFresh
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractTradeAndLiqSpecs Percolator.Verify.AbstractTradeWire1
/-- Exact `FreshCtx` stack layout built by `handleClearDeadLeg` on `sf > 0`. -/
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
/-- Live market verification witness produced by `verifyLegMktFresh fData lp freshCtx curSlot false`. -/
def Op13LiveMarketCheck (s : SvmState) (fData lp progId mkt ts tc curSlot : Ptr) : Prop :=
  ∃ mFound : AccountView,
    mFound ≠ 0 ∧ accKey s mFound = (Leg.read s lp).market ∧
    (mFound = mkt ∨ (0 < tc.toNat ∧ findMktInTrailLoop ts (lp + Leg.marketOff) tc s = .ok mFound s ∧
      s.mem mFound = ABI.nonDupMarker)) ∧
    accOwner s mFound = readPubkey s progId ∧ s.readU64 (mFound + ABI.accDataLenOffset) = Market.size ∧
    (Market.read s (AccountView.dataPtr mFound)).magic = MAGIC_MARKET ∧
    ∃ sDone : SvmState, verifyLegFreshAgainstMkt fData lp mFound progId curSlot false s = .ok () sDone
/-- Per-leg live market freshness predicate at portfolio snapshot `s`. -/
def Op13LegMktFresh (s : SvmState) (fData freshCtx progId mkt ts tc curSlot j : Ptr) : Prop :=
  let lp := legPtrAt fData j
  ∃ sCheck sAfter : SvmState,
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sCheck.mem x = s.mem x) ∧ Leg.read sCheck lp = Leg.read s lp ∧
    verifyLegMktFresh fData lp freshCtx curSlot false sCheck = .ok () sAfter ∧
    Op13LiveMarketCheck sCheck fData lp progId mkt ts tc curSlot
/-- Compiled Op-13 shortfall sibling-freshness postcondition on `sSettle` (right before the close). -/
def Op13ShortfallSiblingsFresh (input mkt pfl pid curSlot : Ptr) (sSettle : SvmState) : Prop :=
  let fData := AccountView.dataPtr pfl
  ∃ (mktArr tc ts freshCtx : Ptr) (sCtx sFresh : SvmState),
    tc = (if sSettle.readU64 input > 3 then sSettle.readU64 input - 3 else 0) ∧ (¬ (tc > 0) → ts = 0) ∧
    (tc > 0 → ∃ sPreNc, MemStackOr sSettle sPreNc (fun _ => False) ∧
      AccountView.nextCursor pfl sPreNc = .ok ts sPreNc) ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sCtx.mem x = sSettle.mem x) ∧
    Op13FreshCtx sCtx freshCtx mktArr pid mkt ts tc ∧
    checkAllLegsFreshLoop fData freshCtx curSlot 0 false sCtx = .ok () sFresh ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read sFresh (legPtrAt fData j) = Leg.read sSettle (legPtrAt fData j)) ∧
    (∀ j : UInt64, j.toNat < 8 → (legAt sSettle fData j).active ≠ 0 → (legAt sSettle fData j).side ≠ SIDE_FLAT →
      (legAt sSettle fData j).lastRefreshSlot = curSlot ∧
      Op13LegMktFresh sSettle fData freshCtx pid mkt ts tc curSlot j)
private theorem Op13FreshCtx.preserve {s t : SvmState} {freshCtx mktArr progId mkt ts tc : Ptr} {k : Nat}
    (hCtx : Op13FreshCtx s freshCtx mktArr progId mkt ts tc)
    (hFrame : AccountFrameAuto.StepFrame (fun _ => False) k s t) :
    Op13FreshCtx t freshCtx mktArr progId mkt ts tc := by
  have hRd {b o : Ptr} {sz : Nat} (hLo : s.stackSp.toNat ≤ b.toNat) (hFit : b.toNat + sz < 2 ^ 64)
      (hO : o.toNat + 8 ≤ sz := by decide) : t.readU64 (b + o) = s.readU64 (b + o) := by
    have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => hFrame.mem x (not_or.mpr ⟨Nat.not_lt.mpr ?_, id⟩)
    unfold inSpan at hx
    omega
  exact ⟨hCtx.nonZero, (hRd hCtx.belowFresh hCtx.freshFits).trans hCtx.progIdEq,
    (hRd hCtx.belowFresh hCtx.freshFits).trans hCtx.mktArrEq,
    (hRd hCtx.belowFresh hCtx.freshFits).trans hCtx.nArrEq,
    (hRd hCtx.belowFresh hCtx.freshFits).trans hCtx.trailStart,
    (hRd hCtx.belowFresh hCtx.freshFits).trans hCtx.trailCnt,
    (hRd hCtx.belowArr hCtx.arrFits).trans hCtx.mkt0Eq,
    Nat.le_trans hFrame.spLe hCtx.belowFresh, hCtx.freshFits, Nat.le_trans hFrame.spLe hCtx.belowArr, hCtx.arrFits⟩
private theorem findMktInArrLoop_one {s : SvmState} {mktArr mkt lpKey res : Ptr}
    (hM0 : s.readU64 (mktArr + 0) = mkt) (hRun : findMktInArrLoop mktArr lpKey 0 1 s = .ok res s) :
    (res = mkt ∧ accKey s mkt = readPubkey s lpKey) ∨ res = 0 := by
  rw [findMktInArrLoop, dite_eq_left (by decide : (0 : UInt64) < 1)] at hRun
  svm_symexec +split hRun
  · exact Or.inl ⟨hret.trans hM0, hM0 ▸ hc⟩
  · rw [findMktInArrLoop, dite_eq_right (by decide : ¬ ((0 : UInt64) + 1 < 1))] at hRun
    exact Or.inr (pure_ok_iff .. |>.mp hRun).1
private theorem verifyLegFreshAgainstMkt_hdr {fData lp mFound progId curSlot : Ptr} {s sDone : SvmState}
    (h : verifyLegFreshAgainstMkt fData lp mFound progId curSlot false s = .ok () sDone) :
    accOwner s mFound = readPubkey s progId ∧ s.readU64 (mFound + ABI.accDataLenOffset) = Market.size ∧
    (Market.read s (AccountView.dataPtr mFound)).magic = MAGIC_MARKET := by
  unfold verifyLegFreshAgainstMkt at h
  svm_symexec h
  exact ⟨‹_›, hreq, hreq_1⟩
private theorem verifyLegMktFresh_op13_live {fData lp freshCtx mktArr progId mkt ts tc curSlot : Ptr}
    {s sAfter : SvmState} (hCtx : Op13FreshCtx s freshCtx mktArr progId mkt ts tc) (hRoom : StackRoom s 24)
    (hRun : verifyLegMktFresh fData lp freshCtx curSlot false s = .ok () sAfter) :
    AccountFrameAuto.StepFrame (fun _ => False) 24 s sAfter ∧
    Op13LiveMarketCheck s fData lp progId mkt ts tc curSlot := by
  have hFrame : AccountFrameAuto.StepFrame (fun _ => False) 24 s sAfter := by
    have hR := hRun
    unfold verifyLegMktFresh verifyLegFreshAgainstMkt at hR
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false] at hR
    svm_symexec +split hR using [findMktInArrLoop_pure, findMktInTrailLoop_readback, effQtyCeil,
      Specs.margin_frame, Specs.ceilSat_frame]
    all_goals
      subst_vars
      first | svm_step_compose | exact .refl _ _ _
  unfold verifyLegMktFresh FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr
    FreshCtx.get_trailStart FreshCtx.get_trailCnt at hRun
  svm_peel_all hRun
  rw [hCtx.progIdEq, hCtx.mktArrEq, hCtx.nArrEq, hCtx.trailStart, hCtx.trailCnt] at hRun
  simp only [show (1 : UInt64) > 0 by decide, ↓reduceIte] at hRun
  obtain ⟨m1, s1, hArr, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hS1 : s1 = s := findMktInArrLoop_pure mktArr (lp + Leg.marketOff) 0 1 s m1 s1 hArr
  subst s1
  have hTrail (hM10 : m1 = 0) : Op13LiveMarketCheck s fData lp progId mkt ts tc curSlot := by
    subst m1
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hRun
    by_cases htc : tc > 0
    · simp only [htc, ↓reduceIte] at hRun
      obtain ⟨mFound, s2, hFind, hT⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨hS2, hTr⟩ := findMktInTrailLoop_readback hFind
      subst s2
      svm_symexec hT
      obtain ⟨hOwn, hLen, hMag⟩ := verifyLegFreshAgainstMkt_hdr hT
      exact ⟨mFound, hreq, (hTr hreq).1, Or.inr ⟨UInt64.lt_iff_toNat_lt.mp htc, hFind, (hTr hreq).2⟩,
        hOwn, hLen, hMag, sAfter, hT⟩
    · simp only [htc, ↓reduceIte] at hRun
      svm_symexec hRun
  rcases findMktInArrLoop_one hCtx.mkt0Eq hArr with ⟨hM1, hKey⟩ | hM1
  · by_cases hm0 : mkt = 0
    · exact ⟨hFrame, hTrail (hM1.trans hm0)⟩
    · subst m1
      simp only [bne_iff_ne, ne_eq, hm0, not_false_eq_true, ↓reduceIte] at hRun
      svm_symexec hRun
      obtain ⟨hOwn, hLen, hMag⟩ := verifyLegFreshAgainstMkt_hdr hRun
      exact ⟨hFrame, mkt, hm0, hKey, Or.inl rfl, hOwn, hLen, hMag, sAfter, hRun⟩
  · exact ⟨hFrame, hTrail hM1⟩
/-- Per-leg extraction from compiled `checkAllLegsFreshLoop` for Op 13. -/
theorem checkAllLegsFreshLoop_op13_mkt {fData freshCtx mktArr progId mkt ts tc curSlot : Ptr}
    (hp : portfolioLayout.frame fData) (idx : UInt64) {s post : SvmState}
    (hCtx : Op13FreshCtx s freshCtx mktArr progId mkt ts tc)
    (hRoom : StackRoom s ((8 - idx.toNat) * 24))
    (hLoop : checkAllLegsFreshLoop fData freshCtx curSlot idx false s = .ok () post) :
    AccountFrameAuto.StepFrame (fun _ => False) ((8 - idx.toNat) * 24) s post ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt fData j)).active ≠ 0 → (Leg.read s (legPtrAt fData j)).side ≠ SIDE_FLAT →
      Op13LegMktFresh s fData freshCtx progId mkt ts tc curSlot j := by
  induction idx using checkAllLegsFreshLoop.induct fData generalizing s with
  | case1 idx hge =>
    rw [checkAllLegsFreshLoop, dite_eq_left hge] at hLoop
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hLoop
    exact ⟨.refl _ _ _, fun _ hj _ => absurd (ge8_of_ge hge) (by omega)⟩
  | case2 idx hlt ih =>
    have h8 := lt8_of_not_ge hlt
    have hs := succ_toNat h8
    let P (st : SvmState) (j : UInt64) := (Leg.read st (legPtrAt fData j)).active ≠ 0 →
      (Leg.read st (legPtrAt fData j)).side ≠ SIDE_FLAT → Op13LegMktFresh st fData freshCtx progId mkt ts tc curSlot j
    have hFin {sMid : SvmState} (hMid : AccountFrameAuto.StepFrame (fun _ => False) 24 s sMid)
        (hNext : checkAllLegsFreshLoop fData freshCtx curSlot (idx + 1) false sMid = .ok () post) (hHere : P s idx) :
        AccountFrameAuto.StepFrame (fun _ => False) ((8 - idx.toNat) * 24) s post ∧
        ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → P s j := by
      obtain ⟨hRest, hAll⟩ := ih (hCtx.preserve hMid) (hMid.stack.room_after (hRoom.mono (by omega))) hNext
      refine And.intro ((hMid.trans_same hRest).relax (k₂ := (8 - idx.toNat) * 24) (by omega))
        (Specs.legRange_step (b := 8) (Q := P s) h8 hHere fun j hj hj8 hAct hSide => ?_)
      have hVal := portfolioLayout.slot_spanValid hp hj8
      have hLegEq : Leg.read sMid (legPtrAt fData j) = Leg.read s (legPtrAt fData j) :=
        Leg.read_eq_of_mem_agree hVal (hMid.accMemUnchanged (Nat.le_trans hRoom.2 hVal.1) (fun _ _ => id))
      obtain ⟨sChk, sAft, hChkAcc, hChkLeg, hV, hLive⟩ := hAll j hj hj8 (hLegEq ▸ hAct) (hLegEq ▸ hSide)
      exact ⟨sChk, sAft, fun x hx => (hChkAcc x hx).trans (hMid.mem x (not_or.mpr
        ⟨Nat.not_lt.mpr (Nat.le_trans hRoom.2 (Nat.le_trans (by decide) hx)), id⟩)), hChkLeg.trans hLegEq, hV, hLive⟩
    rw [checkAllLegsFreshLoop, dite_eq_right hlt] at hLoop
    svm_symexec +split hLoop
    · obtain ⟨_, s5, hVer, hLoop⟩ := (bind_ok_iff ..).mp hLoop
      obtain ⟨hStep, hLive⟩ := verifyLegMktFresh_op13_live hCtx (hRoom.mono (by omega)) hVer
      exact hFin hStep hLoop fun _ _ => ⟨s, s5, fun _ _ => rfl, rfl, hVer, hLive⟩
    · exact absurd hCtx.nonZero hc_2
    · exact hFin (.refl _ _ _) hLoop fun _ hS => absurd hS hc_1
    · exact hFin (.refl _ _ _) hLoop fun hA => absurd hA hc
private theorem build_freshCtx_step {input mkt pfl pid fData curSlot : Ptr} {R : SolanaM Unit}
    {s sPost : SvmState} (hRoom : StackRoom s 248)
    (hRun : (do
      let n ← Input.numAccounts input
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let tc := if n > 3 then n - 3 else 0
      let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pid
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 ts
      storeU64 freshCtx 32 tc
      checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      R : SolanaM Unit) s = .ok () sPost) :
    ∃ (mktArr tc ts freshCtx : Ptr) (sCtx sFresh : SvmState),
      tc = (if s.readU64 input > 3 then s.readU64 input - 3 else 0) ∧ (¬ (tc > 0) → ts = 0) ∧
      (tc > 0 → ∃ sPreNc, MemStackOr s sPreNc (fun _ => False) ∧ AccountView.nextCursor pfl sPreNc = .ok ts sPreNc) ∧
      Op13FreshCtx sCtx freshCtx mktArr pid mkt ts tc ∧ MemStackOr s sCtx (fun _ => False) ∧
      StackRoom sCtx 192 ∧ checkAllLegsFreshLoop fData freshCtx curSlot 0 false sCtx = .ok () sFresh := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have ⟨hSpLo, hSpHi⟩ := hRoom
  svm_symexec +split hRun
  all_goals
    obtain ⟨_, sFresh, hLoop, _⟩ := (bind_ok_iff ..).mp hRun
    rw [show s₂.stackSp = mktArr from hs₂ ▸ hs₁ ▸ rfl] at halloc_1
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hArrEq : mktArr = freshCtx + 40 :=
      UInt64.toNat_inj.mp ((u64_add_toNat_noWrap (by omega)).trans (by omega) |>.symm)
    have hArrNat : mktArr.toNat = freshCtx.toNat + 40 := by rw [hArrEq, u64_add_toNat_noWrap (by omega), h40]
    have hD (st : SvmState) (oR oW v : UInt64) (hd : FieldSpan.disjoint ⟨oR, 8⟩ ⟨oW, 8⟩ = true := by decide)
        (hR : oR.toNat + 8 ≤ 48 := by decide) (hW : oW.toNat + 8 ≤ 48 := by decide) :
        (st.writeU64 (freshCtx + oW) v).readU64 (freshCtx + oR) = st.readU64 (freshCtx + oR) :=
      readU64_writeU64_field_disj st freshCtx oR oW v hd (by omega) (by omega)
    refine ⟨mktArr, _, (by first | exact ts | exact 0), freshCtx, s₈, sFresh, rfl,
      fun hN => by first | rfl | exact absurd hc hN,
      fun hP => by first | exact absurd hP hc | exact ⟨s₂, by svm_frame_close, hcursor⟩,
      ?_, by svm_frame_close, StackStep.room_after (hRoom.mono (by decide)) hstack, hLoop⟩
    rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃]
    refine ⟨fun hz => by
        rw [hz, show (0 : UInt64).toNat = 0 from rfl] at halloc_1
        omega, ?_, ?_, ?_, ?_, readU64_writeU64_same' _ _ _, ?_,
      Nat.le_refl _, by omega, show freshCtx.toNat ≤ mktArr.toNat from by omega, by omega⟩
    · rw [hD _ 0 32, hD _ 0 24, hD _ 0 16, hD _ 0 8, readU64_writeU64_same']
    · rw [hD _ 8 32, hD _ 8 24, hD _ 8 16, readU64_writeU64_same']
    · rw [hD _ 16 32, hD _ 16 24, readU64_writeU64_same']
    · rw [hD _ 24 32, readU64_writeU64_same']
    · rw [show mktArr + 0 = freshCtx + 40 by rw [hArrEq, u64_add_0],
        hD _ 40 32, hD _ 40 24, hD _ 40 16, hD _ 40 8, hD _ 40 0,
        ← show mktArr + 0 = freshCtx + 40 by rw [hArrEq, u64_add_0]]
      exact hs₂ ▸ readU64_writeU64_same' _ _ _
/-- **Op 13 (`handleClearDeadLeg`) Compiled Sibling-Freshness Theorem (Issue #160 / #25 fix).** -/
theorem handleClearDeadLeg_shortfall_siblings_fresh {input : Ptr} {s sPost : SvmState}
    (hRoom : StackRoom s 360) (hRun : handleClearDeadLeg input s = .ok () sPost)
    (hFrame : ∀ dex mkt pfl slice pid sP,
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) sP →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl)) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (sClk sSettle : SvmState) (curSlot slotIdx sf : UInt64),
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) s ∧
      Core.Kernels.getClockSlot s = .ok curSlot sClk ∧ slotIdx.toNat < 8 ∧
      findLegLoop (AccountView.dataPtr pfl) (Market.read s (AccountView.dataPtr mkt)).marketId 0 sClk =
        .ok slotIdx sClk ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr pfl) slotIdx curSlot true sClk = .ok sf sSettle ∧
      MemStackOr s sClk (fun _ => False) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
        legAt sSettle (AccountView.dataPtr pfl) j = legAt s (AccountView.dataPtr pfl) j) ∧
      (sf > 0 → Op13ShortfallSiblingsFresh input mkt pfl pid curSlot sSettle) := by
  unfold handleClearDeadLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  have hSp : sP = s := by
    unfold DexMarketPortfolioAccs.unpack unpack3 at hParse
    svm_symexec hParse
    exact hpost
  subst sP
  have pf := hFrame dex mkt pfl slice pid s hParse
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  have hS1 : s1 = s := by
    have hD : DMPChecks dex mkt pfl pid s = .ok () s1 := hChk
    simp only [DMPChecks, bind_ok_iff] at hD
    obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, _, _, h5, h6⟩ := hD
    have e2 := PureM.requireWritable _ _ _ _ _ (PureM.requireWritable _ _ s _ _ h1 ▸ h2)
    have e4 := (dmp_checkOwnedMagic_ok (PureM.requireWritable _ _ _ _ _ (e2 ▸ h3) ▸ h4)).2.2.2
    exact (dmp_checkOwnedMagic_ok ((dmp_checkOwnedMagic_ok (e4 ▸ h5)).2.2.2 ▸ h6)).2.2.2
  subst s1
  svm_symexec h
  bdn curSlot sClk hClk
  obtain ⟨hClkM, hClkS⟩ := o13_clock (hRoom.mono (by omega)) hClk
  svm_symexec h
  bdn slotIdx sF hFind
  obtain ⟨hSF, _⟩ := findLegLoop_spec _ _ _ _ _ _ hFind
  subst sF
  rw [show sClk.readU64 (AccountView.dataPtr mkt + Market.marketIdOff) =
    (Market.read s (AccountView.dataPtr mkt)).marketId from
    congrArg Market.marketId (Market.read_eq_of_memStackOr pf.vm hClkM (fun _ _ hx => hx))] at hFind
  svm_symexec h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_1
  bdn sf sSettle hSettle
  obtain ⟨_, _, _, _, cSettle, _, _, hSettleS⟩ :=
    o10_core pf hi curSlot true sClk sSettle sf rfl rfl rfl rfl (o13_room hRoom hClkS (by omega)) hSettle
  refine ⟨dex, mkt, pfl, slice, pid, sClk, sSettle, curSlot, slotIdx, sf, hParse, hClk, hi, hFind, hSettle, hClkM,
    fun j hj hne => (Ctx.other_leg pf hi hj (Ne.symm hne) cSettle).trans
      (Leg.read_eq_of_memStackOr (pf.leg hj).vl hClkM (fun _ _ hx => hx)), fun hSfPos => ?_⟩
  rw [ite_eq_left hSfPos] at h
  obtain ⟨mktArr, tc, ts, freshCtx, sCtx, sFresh, hTc, hTs0, hTsPos, hCtx, hMemCtx, hCtxRoom, hLoop⟩ :=
    build_freshCtx_step (o13_room hRoom (hClkS.trans hSettleS) (by omega)) h
  have hp : portfolioLayout.frame (AccountView.dataPtr pfl) := ⟨pf.vp.1, pf.vp.2⟩
  obtain ⟨hLoopFrame, hMktFresh⟩ := checkAllLegsFreshLoop_op13_mkt hp 0 hCtx (hCtxRoom.mono (by decide)) hLoop
  have hAccCtx (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) : sCtx.mem x = sSettle.mem x :=
    hMemCtx x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx), id⟩)
  have hLegCtx (j : UInt64) (hj : j.toNat < 8) :
      Leg.read sCtx (legPtrAt (AccountView.dataPtr pfl) j) = Leg.read sSettle (legPtrAt (AccountView.dataPtr pfl) j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl hMemCtx (fun _ _ hx => hx)
  refine ⟨mktArr, tc, ts, freshCtx, sCtx, sFresh, hTc, hTs0, hTsPos, hAccCtx, hCtx, hLoop, fun j hj =>
    (Leg.read_eq_of_mem_agree (portfolioLayout.slot_spanValid hp hj)
      (hLoopFrame.accMemUnchanged (Nat.le_trans hCtxRoom.2 (portfolioLayout.slot_spanValid hp hj).1)
        (fun _ _ => id))).trans (hLegCtx j hj), fun j hj hA hS => ?_⟩
  have hEqJ := hLegCtx j hj
  have hEqAt : legAt sCtx (AccountView.dataPtr pfl) j = legAt sSettle (AccountView.dataPtr pfl) j := hEqJ
  obtain ⟨sChk, sAft, hChkAcc, hChkLeg, hV, hLive⟩ := hMktFresh j (Nat.zero_le _) hj (hEqJ ▸ hA) (hEqJ ▸ hS)
  exact ⟨hEqAt ▸ checkAllLegsFreshLoop_snapshot hp hCtxRoom hLoop j hj (hEqAt ▸ hA) (hEqAt ▸ hS),
    sChk, sAft, fun x hx => (hChkAcc x hx).trans (hAccCtx x hx), hChkLeg.trans hEqJ, hV, hLive⟩
end Percolator.Verify.AbstractClearDeadLegFresh
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractClearDeadLegFresh."
