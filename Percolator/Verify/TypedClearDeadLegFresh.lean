/-
  Percolator.Verify.TypedClearDeadLegFresh (Issue #160 / #25 fix)
  Compiled Op 13 (`handleClearDeadLeg` and `Core.dispatch`) sibling-freshness theorems.
-/
import Percolator.Verify.TypedClearDeadLegFreshLoop

set_option autoImplicit false

namespace Percolator.Verify.TypedClearDeadLegFresh

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedTradeAndLiqSpecs Percolator.Verify.TypedTradeWire1

/-- Compiled Op-13 shortfall sibling-freshness postcondition on `sSettle` (right before the close):
    the compiled `checkAllLegsFreshLoop fData freshCtx curSlot 0 false` guard runs and guarantees
    that every active non-flat sibling leg `j < 8` has `lastRefreshSlot = curSlot` (via
    `checkAllLegsFreshLoop_snapshot`) AND passes `verifyLegMktFresh` against `mkt` or a canonical
    trailing market account in the transaction. -/
def Op13ShortfallSiblingsFresh (input mkt pid fData curSlot : Ptr) (sSettle : SvmState) : Prop :=
  ∃ (mktArr tc ts freshCtx : Ptr) (sCtx sFresh : SvmState),
    tc = (if sSettle.readU64 input > 3 then sSettle.readU64 input - 3 else 0) ∧
    (¬ (tc > 0) → ts = 0) ∧
    Op13FreshCtx sCtx freshCtx mktArr pid mkt ts tc ∧
    checkAllLegsFreshLoop fData freshCtx curSlot 0 false sCtx = .ok () sFresh ∧
    (∀ j : UInt64, j.toNat < 8 →
      Leg.read sFresh (legPtrAt fData j) = Leg.read sSettle (legPtrAt fData j)) ∧
    (∀ j : UInt64, j.toNat < 8 →
      (legAt sSettle fData j).active ≠ 0 →
      (legAt sSettle fData j).side ≠ SIDE_FLAT →
      (legAt sSettle fData j).lastRefreshSlot = curSlot ∧
      Op13LegMktFresh sSettle fData freshCtx pid mkt ts tc curSlot j)

private theorem stack_ctx_reads {s2 : SvmState} {freshCtx mktArr progId mkt ts tc : Ptr}
    (hArrEq : mktArr = freshCtx + 40) (hFit : freshCtx.toNat + 48 < 2 ^ 64)
    (hSp : freshCtx.toNat ≥ 200) (hM0 : s2.readU64 (mktArr + 0) = mkt) :
    let s3 := withStackSp s2 freshCtx
    let s4 := s3.writeU64 (freshCtx + 0) progId
    let s5 := s4.writeU64 (freshCtx + 8) mktArr
    let s6 := s5.writeU64 (freshCtx + 16) 1
    let s7 := s6.writeU64 (freshCtx + 24) ts
    let s8 := s7.writeU64 (freshCtx + 32) tc
    Op13FreshCtx s8 freshCtx mktArr progId mkt ts tc := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hDisj (st : SvmState) (offR offW v : UInt64)
      (hd : FieldSpan.disjoint ⟨offR, 8⟩ ⟨offW, 8⟩ = true)
      (hR : offR.toNat + 8 ≤ 48) (hW : offW.toNat + 8 ≤ 48) :
      (st.writeU64 (freshCtx + offW) v).readU64 (freshCtx + offR) = st.readU64 (freshCtx + offR) :=
    readU64_writeU64_field_disj st freshCtx offR offW v hd (by omega) (by omega)
  have hArrNat : mktArr.toNat = freshCtx.toNat + 40 := by
    rw [hArrEq, u64_add_toNat_noWrap (by omega), h40]
  have hM0Eq : mktArr + 0 = freshCtx + 40 := by rw [hArrEq, u64_add_0]
  have hNz : freshCtx ≠ 0 := by
    intro hz
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [hz, h0] at hSp
    omega
  refine ⟨hNz, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _, by omega, ?_, by omega⟩
  · rw [hDisj _ 0 32 _ (by decide) (by decide) (by decide), hDisj _ 0 24 _ (by decide) (by decide) (by decide),
      hDisj _ 0 16 _ (by decide) (by decide) (by decide), hDisj _ 0 8 _ (by decide) (by decide) (by decide),
      readU64_writeU64_same']
  · rw [hDisj _ 8 32 _ (by decide) (by decide) (by decide), hDisj _ 8 24 _ (by decide) (by decide) (by decide),
      hDisj _ 8 16 _ (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [hDisj _ 16 32 _ (by decide) (by decide) (by decide), hDisj _ 16 24 _ (by decide) (by decide) (by decide),
      readU64_writeU64_same']
  · rw [hDisj _ 24 32 _ (by decide) (by decide) (by decide), readU64_writeU64_same']
  · exact readU64_writeU64_same' _ _ _
  · rw [hM0Eq, hDisj _ 40 32 _ (by decide) (by decide) (by decide),
      hDisj _ 40 24 _ (by decide) (by decide) (by decide), hDisj _ 40 16 _ (by decide) (by decide) (by decide),
      hDisj _ 40 8 _ (by decide) (by decide) (by decide), hDisj _ 40 0 _ (by decide) (by decide) (by decide),
      ← hM0Eq]
    exact hM0
  · change freshCtx.toNat ≤ mktArr.toNat
    omega

private theorem build_freshCtx_step {input mkt pfl progId fData curSlot : Ptr} {R : SolanaM Unit}
    {s sPost : SvmState} (hRoom : StackRoom s 248)
    (hRun : (do
      let n ← Input.numAccounts input
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let tc := if n > 3 then n - 3 else 0
      let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progId
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 ts
      storeU64 freshCtx 32 tc
      checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      R : SolanaM Unit) s = .ok () sPost) :
    ∃ (mktArr tc ts freshCtx : Ptr) (sCtx sFresh : SvmState),
      tc = (if s.readU64 input > 3 then s.readU64 input - 3 else 0) ∧
      (¬ (tc > 0) → ts = 0) ∧
      Op13FreshCtx sCtx freshCtx mktArr progId mkt ts tc ∧
      MemStackOr s sCtx (fun _ => False) ∧
      StackRoom sCtx 192 ∧
      checkAllLegsFreshLoop fData freshCtx curSlot 0 false sCtx = .ok () sFresh ∧
      R sFresh = .ok () sPost := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hSpLo := hRoom.1
  have hSpHi := hRoom.2
  svm_symexec +split hRun
  all_goals
    obtain ⟨_, sFresh, hLoop, hRest⟩ := (bind_ok_iff ..).mp hRun
    have hCtxRoom : StackRoom s₈ 192 := StackStep.room_after (hRoom.mono (by decide)) hstack
    have hFrame : MemStackOr s s₈ (fun _ => False) := by svm_frame_close
    have hSp2 : s₂.stackSp = mktArr := by
      rw [hs₂, hs₁]
      rfl
    rw [hSp2] at halloc_1
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hArrEq : mktArr = freshCtx + 40 :=
      UInt64.toNat_inj.mp (by
        rw [u64_add_toNat_noWrap (by omega)]
        omega)
    have hM0 : s₂.readU64 (mktArr + 0) = mkt := hs₂ ▸ readU64_writeU64_same' _ _ _
    refine ⟨mktArr, (if s.readU64 input > 3 then s.readU64 input - 3 else 0),
      (by first | exact ts | exact 0), freshCtx, s₈, sFresh, rfl, ?_, ?_, hFrame, hCtxRoom, hLoop, hRest⟩
    · intro hNot
      first | rfl | exact absurd hc hNot
    · rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃]
      exact stack_ctx_reads hArrEq (by omega) (by omega) hM0

private theorem dmpChecks_pure {dex mkt pfl pid : AccountView} {s t : SvmState}
    (h : DMPChecks dex mkt pfl pid s = .ok () t) : t = s := by
  simp only [DMPChecks, bind_ok_iff] at h
  obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, _, _, h5, h6⟩ := h
  have e1 := PureM.requireWritable _ _ s _ _ h1
  have e2 := PureM.requireWritable _ _ _ _ _ (e1 ▸ h2)
  have e3 := PureM.requireWritable _ _ _ _ _ (e2 ▸ h3)
  obtain ⟨_, _, _, e4⟩ := dmp_checkOwnedMagic_ok (e3 ▸ h4)
  obtain ⟨_, _, _, e5⟩ := dmp_checkOwnedMagic_ok (e4 ▸ h5)
  exact (dmp_checkOwnedMagic_ok (e5 ▸ h6)).2.2.2

/-- **Op 13 (`handleClearDeadLeg`) Compiled Sibling-Freshness Theorem (Issue #160 / #25 fix).**
    For every successful compiled `handleClearDeadLeg input s = .ok () sPost` whose target dead leg
    settles with bankrupt shortfall `sf > 0`, the compiled `checkAllLegsFreshLoop fData freshCtx curSlot 0 false`
    guard runs before the close and enforces that on the pre-close snapshot (`sSettle` / `sFresh`),
    EVERY active non-flat sibling leg `j < 8` has `lastRefreshSlot = curSlot` (directly reusing
    `TypedTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot`) AND passes `verifyLegMktFresh` against
    a live market account passed in the transaction (`mkt` or a trailing market in `freshCtx`). -/
theorem handleClearDeadLeg_shortfall_siblings_fresh
    {input : Ptr} {s sPost : SvmState}
    (hRoom : StackRoom s 360)
    (hRun : handleClearDeadLeg input s = .ok () sPost)
    (hFrame : ∀ dex mkt pfl slice pid sP,
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) sP →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl)) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (sClk sSettle : SvmState) (curSlot slotIdx sf : UInt64),
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) s ∧
      Core.Kernels.getClockSlot s = .ok curSlot sClk ∧
      findLegLoop (AccountView.dataPtr pfl) (Market.read s (AccountView.dataPtr mkt)).marketId 0 sClk =
        .ok slotIdx sClk ∧
      slotIdx.toNat < 8 ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr pfl) slotIdx curSlot true sClk = .ok sf sSettle ∧
      (sf > 0 → Op13ShortfallSiblingsFresh input mkt pid (AccountView.dataPtr pfl) curSlot sSettle) := by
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
  have hS1 : s1 = s := dmpChecks_pure hChk
  subst s1
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hS2⟩ := (Market.require_dex_ok_iff ..).mp hR1
  subst s2
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hS3⟩ := (PortfolioHeader.require_dex_ok_iff ..).mp hR2
  subst s3
  svm_symexec h
  obtain ⟨curSlot, sClk, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hClkM, hClkS⟩ := o13_clock (hRoom.mono (by omega)) hClk
  obtain ⟨mid, sMid, hMidL, h⟩ := (bind_ok_iff ..).mp h
  have hMidE := SvmStep.ok.inj hMidL
  have hMidV : mid = (Market.read sClk (AccountView.dataPtr mkt)).marketId := hMidE.1.symm
  have hSMid : sMid = sClk := hMidE.2.symm
  subst mid
  subst sMid
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSF, hFR⟩ := findLegLoop_spec _ _ _ _ _ _ hFind
  subst sF
  have hMidEq : (Market.read sClk (AccountView.dataPtr mkt)).marketId =
      (Market.read s (AccountView.dataPtr mkt)).marketId := by
    have hM := Market.read_eq_of_memStackOr pf.vm hClkM (fun _ _ hx => hx)
    rw [hM]
  rw [hMidEq] at hFind
  obtain ⟨_, sReqS, hSlotReq, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSlotB, hSReq⟩ := (require_ok_iff ..).mp hSlotReq
  subst sReqS
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotB)
  have hAct := o10_first hFR hi
  obtain ⟨_, sMktR, hMktReq, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hSMkt⟩ := (Leg.require_market_ok_iff ..).mp hMktReq
  subst sMktR
  svm_symexec h
  obtain ⟨sf, sSettle, hSettle, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hSettleS, _⟩ := o13_settle_cert pf hi (o13_room hRoom hClkS (by omega)) hAct hSettle
  refine ⟨dex, mkt, pfl, slice, pid, sClk, sSettle, curSlot, slotIdx, sf,
    hParse, hClk, hFind, hi, hSettle, fun hSfPos => ?_⟩
  rw [ite_eq_left hSfPos] at h
  have hRoomSettle : StackRoom sSettle 248 := o13_room hRoom (hClkS.trans hSettleS) (by omega)
  obtain ⟨mktArr, tc, ts, freshCtx, sCtx, sFresh, hTc, hTs0, hCtx, hMemCtx, hCtxRoom, hLoop, _⟩ :=
    build_freshCtx_step hRoomSettle h
  have hp : portfolioLayout.frame (AccountView.dataPtr pfl) := ⟨pf.vp.1, pf.vp.2⟩
  have hSnap := checkAllLegsFreshLoop_snapshot hp hCtxRoom hLoop
  obtain ⟨hLoopFrame, hMktFresh⟩ := checkAllLegsFreshLoop_op13_mkt hp 0 hCtx (hCtxRoom.mono (by decide)) hLoop
  have hAccCtx (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) : sCtx.mem x = sSettle.mem x :=
    hMemCtx x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx), id⟩)
  have hLegCtx (j : UInt64) (hj : j.toNat < 8) :
      Leg.read sCtx (legPtrAt (AccountView.dataPtr pfl) j) =
        Leg.read sSettle (legPtrAt (AccountView.dataPtr pfl) j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl hMemCtx (fun _ _ hx => hx)
  have hLegFresh (j : UInt64) (hj : j.toNat < 8) :
      Leg.read sFresh (legPtrAt (AccountView.dataPtr pfl) j) =
        Leg.read sSettle (legPtrAt (AccountView.dataPtr pfl) j) := by
    have hVal := portfolioLayout.slot_spanValid hp hj
    have hEq := Leg.read_eq_of_mem_agree hVal
      (hLoopFrame.accMemUnchanged (Nat.le_trans hCtxRoom.2 hVal.1) (fun _ _ => id))
    exact hEq.trans (hLegCtx j hj)
  refine ⟨mktArr, tc, ts, freshCtx, sCtx, sFresh, hTc, hTs0, hCtx, hLoop, hLegFresh,
    fun j hj hA hS => ?_⟩
  have hEqJ := hLegCtx j hj
  have hEqAt : legAt sCtx (AccountView.dataPtr pfl) j = legAt sSettle (AccountView.dataPtr pfl) j := hEqJ
  have hSlot := hSnap j hj (hEqAt ▸ hA) (hEqAt ▸ hS)
  have hARead : (Leg.read sCtx (legPtrAt (AccountView.dataPtr pfl) j)).active ≠ 0 := by
    rw [hEqJ]
    exact hA
  have hSRead : (Leg.read sCtx (legPtrAt (AccountView.dataPtr pfl) j)).side ≠ SIDE_FLAT := by
    rw [hEqJ]
    exact hS
  obtain ⟨sChk, sAft, hChkAcc, hChkLeg, hV, hLive⟩ := hMktFresh j (Nat.zero_le _) hj hARead hSRead
  exact ⟨hEqAt ▸ hSlot, sChk, sAft, fun x hx => (hChkAcc x hx).trans (hAccCtx x hx),
    hChkLeg.trans hEqJ, hV, hLive⟩

/-- **`Core.dispatch` Op 13 (`clearDeadLeg`) Sibling-Freshness Theorem over serialized Agave transactions.** -/
theorem core_dispatch_clearDeadLeg_shortfall_siblings_fresh
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hLen : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.clearDeadLeg)
    (hDisp : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    let s := serializeTxWithCpi c metas signers ix progId hCpi
    ∃ (u : DMPCtx c metas signers ix progId) (sClk sSettle : SvmState) (curSlot slotIdx sf : UInt64),
      Core.Kernels.getClockSlot s = .ok curSlot sClk ∧
      findLegLoop (u.b.dataPtr 2) (Market.read s (u.b.dataPtr 1)).marketId 0 sClk = .ok slotIdx sClk ∧
      slotIdx.toNat < 8 ∧
      settleAndRefreshLeg (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) slotIdx curSlot true sClk =
        .ok sf sSettle ∧
      (sf > 0 → Op13ShortfallSiblingsFresh ACC_MEM_LO (u.b.slotPtr 1) u.b.progIdPtr
        (u.b.dataPtr 2) curSlot sSettle) := by
  dsimp only
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hParseIx := hv.parseIxOnly_valid
  have hByte : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) = IxOp.clearDeadLeg := by
    have h0 := serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := 0) hLen
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at h0
    exact (congrFun (serializeTxWithCpi_mem c metas signers ix progId hCpi) _).trans h0
  have hRun : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost := by
    unfold Core.dispatch at hDisp
    svm_symexec hDisp
    cases hParseIx.symm.trans hparse
    simpa (config := { decide := true }) only [u64_add_0, hByte, ↓reduceIte] using hDisp
  have hRunCopy := hRun
  unfold handleClearDeadLeg at hRunCopy
  obtain ⟨⟨dex0, mkt0, pfl0, slice0, pid0⟩, sP0, hP0, h1⟩ := (bind_ok_iff ..).mp hRunCopy
  dsimp only at h1
  obtain ⟨_, s1, hChk, h1⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨_, s2, hR1, h1⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨_, s3, hR2, _⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, _, _, _⟩ := dmp_prefix hCpi hB hP0 hChk hR1 hR2
  have hRoom := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix progId hCpi
    (k := 360) (by omega)
  obtain ⟨dex, mkt, pfl, slice, pid, sClk, sSettle, curSlot, slotIdx, sf,
    hParse, hClk, hFind, hi, hSettle, hFresh⟩ :=
    handleClearDeadLeg_shortfall_siblings_fresh hRoom hRun fun dex' mkt' pfl' slice' pid' sP' hP' => by
      cases hP0.symm.trans hP'
      exact u.pf
  cases hP0.symm.trans hParse
  exact ⟨u, sClk, sSettle, curSlot, slotIdx, sf, hClk, hFind, hi, hSettle, hFresh⟩

end Percolator.Verify.TypedClearDeadLegFresh

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedClearDeadLegFresh."
