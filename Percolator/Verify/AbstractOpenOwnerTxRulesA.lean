/-
  Percolator.Verify.AbstractOpenOwnerTxRulesA — Refresh and liquidation
  transaction-level compiled rule extraction (`refreshTransactionRules`, `liquidateTransactionRules`).
-/
import Percolator.Verify.AbstractOpenOwnerKernelRules
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerTxRulesA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Math
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl
open AbstractLiqMode1Base TypedLiqPhases AbstractTradeAndLiqSpecs AbstractOpenOwnerKernelRules

set_option hygiene false in
scoped macro "open_dmp_prefix" : tactic => `(tactic| (
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, check, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, md, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, pd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, _, _, _, _, _, _, _, _⟩ := dmp_prefix cpi bounds parse check md pd
  subst dex mkt pfl prog parsed s1 s2 s3
  have pf := u.pf
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid cpi
    (k := 2048) (by decide)))

theorem openFindLegReadOnly {f mid i found : UInt64} {s t : SvmState}
    (h : findLegLoop f mid i s = .ok found t) : t = s :=
  (findLegLoop_spec _ _ _ _ _ _ h).1

/-- Shared refresh transition predicate parameterized over the unpacked accounts and post-state. -/
abbrev RefreshTxCore (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice)
    (clockPre clockPost afterFind : SvmState) (slot i : UInt64) (flag : UInt8) (post : SvmState) : Prop :=
  findLegLoop (AccountView.dataPtr pfl) (Market.read clockPost (AccountView.dataPtr mkt)).marketId
    0 clockPost = .ok i afterFind ∧
  Percolator.Core.Kernels.getClockSlot clockPre = .ok slot clockPost ∧ i.toNat < 8 ∧
  flag = (if slice.len ≥ 2 then afterFind.readU8 (slice.ptr + 1) else 0) ∧
  ((flag = 2 ∧ ∃ probePre marked : SvmState,
    MemStackOr afterFind probePre (fun _ => False) ∧
    Leg.set_bankruptMark (legPtrAt (AccountView.dataPtr pfl) i) 1 probePre = .ok () marked ∧
    Leg.set_lastRefreshSlot (legPtrAt (AccountView.dataPtr pfl) i) slot marked = .ok () post) ∨
  (flag = 0 ∧ ∃ shortfall : UInt64, ∃ settled : SvmState,
    settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr pfl) i slot false afterFind = .ok shortfall settled ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i settled = .ok () post))

/-- Shared refresh transaction rule body for `refreshTransactionRules` and `OpenPortfolioRuleDeltaWith`. -/
abbrev RefreshTxRulesBody (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) (post : SvmState) : Prop :=
  ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (prog : Ptr)
    (parsed clockPre clockPost afterFind : SvmState) (slot i : UInt64) (flag : UInt8),
    DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
      .ok (dex, mkt, pfl, slice, prog) parsed ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) clockPre (fun _ => False) ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) clockPost (fun _ => False) ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) afterFind (fun _ => False) ∧
    RefreshTxCore dex mkt pfl slice clockPre clockPost afterFind slot i flag post

theorem refreshRulesCore
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) :
    ∃ (u : DMPCtx c metas signers ix pid) (slice : LeanSVM.ByteSlice)
      (clockPost afterFind : SvmState) (slot i : UInt64) (flag : UInt8),
      DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
        .ok (u.b.slotPtr 0, u.b.slotPtr 1, u.b.slotPtr 2, slice, u.b.progIdPtr)
          (serializeTxWithCpi c metas signers ix pid cpi) ∧
      MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) clockPost (fun _ => False) ∧
      MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) afterFind (fun _ => False) ∧
      StackRoom afterFind 2000 ∧
      RefreshTxCore (u.b.slotPtr 0) (u.b.slotPtr 1) (u.b.slotPtr 2) slice
        (serializeTxWithCpi c metas signers ix pid cpi) clockPost afterFind slot i flag post := by
  unfold handleRefreshLeg at run
  open_dmp_prefix
  svm_symexec h
  obtain ⟨slot, clockPost, clock, h⟩ := (bind_ok_iff ..).mp h
  have clockFrame := (o13_clock (room.mono (by omega)) clock).1
  svm_symexec h using [openFindLegReadOnly]
  have afterRoom : StackRoom clockPost₁ 2000 :=
    (findLegLoop_spec (h := hfindLegLoop)).1 ▸ (o13_clock (room.mono (by omega)) clock).2.room_after
      (need := 2000) (room.mono (by omega))
  have ⟨afterLow, afterHigh⟩ := afterRoom
  svm_symexec +split h 2
  all_goals
    refine ⟨u, slice, clockPost, clockPost₁, slot, _, _, parse,
      clockFrame, (findLegLoop_spec (h := hfindLegLoop)).1 ▸ clockFrame, afterRoom,
      hfindLegLoop, clock, UInt64.lt_iff_toNat_lt.mp hreq_1,
      by first | exact (ite_eq_left hc).symm | exact (ite_eq_right hc).symm, ?_⟩
    rcases ifRun h with ⟨probe, h⟩ | ⟨_, h⟩
    · refine Or.inl ⟨beq_iff_eq.mp probe, ?_⟩
      svm_symexec +split h using [ceilSat_frame]
      all_goals try omega
      all_goals exact ⟨clockPost₁₁, clockPost₁₂, hF₁.to_memStackOr afterHigh,
        (storeU8_ok_iff ..).mpr hclockPost₁₂, (storeU64_ok_iff ..).mpr hclockPost₁₃⟩
    · obtain ⟨zero, h⟩ := bind_require_ok h
      exact Or.inr ⟨beq_iff_eq.mp zero, (bind_ok_iff ..).mp h⟩

theorem refreshTransactionRules
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) :
    RefreshTxRulesBody c metas signers ix pid cpi post := by
  obtain ⟨u, slice, clockPost, afterFind, slot, i, flag, parse, hcp, haf, _, hfind, hclk, hi, hfl, hbr⟩ :=
    refreshRulesCore bounds run
  exact ⟨u.b.slotPtr 0, u.b.slotPtr 1, u.b.slotPtr 2, slice, u.b.progIdPtr, _, _, clockPost,
    afterFind, slot, i, flag, parse, MemStackOr.refl _ _, hcp, haf, hfind, hclk, hi, hfl, hbr⟩

local macro "peel " h:ident " with " v:rcasesPat st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

private theorem openLiqSideEff {m : Ptr} {side : UInt8} {raw r : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (run : sideEffQty m side raw s = .ok r t) :
    sideEffQty m side raw s = .ok r t ∧ SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  refine ⟨run, AccountFrameAuto.StepFrame.iff_symFrame.mp ?_⟩
  svm_symexec +split run using [sideEffQty, effQtyCeil]
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose

private theorem openLiqPostFresh (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock
      legMm shortfall mode side tail s0 = .ok () sPost) :
    (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
    (mode = 1 ∨ 0 < shortfall.toNat) ∧ ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
      sideEffQty (AccountView.dataPtr mkt) side rawClose s0 = .ok closeEff sE ∧
      liqFee.toNat = liqFeeExact closeEff.toNat (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
        (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) ∧
      StepOK s0 sFeeIn 56 ∧ liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧ tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  svm_symexec +split h using [openLiqSideEff, effQtyCeil, AbstractKernelInvPfl.closeCap_frame, margin_frame]
  all_goals
    have same : Market.read s0₂ mkt.dataPtr = Market.read s0 mkt.dataPtr := by svm_frame_close
    have hb : s0₂.readU64 (mkt.dataPtr + Market.liqFeeBpsOff) = _ := congrArg Market.liqFeeBps same
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, hBlock, hTail⟩ := (bind_ok_iff ..).mp h
    have e := MathAuto.toNat_add_eq hadd
    have e1 := MathAuto.toNat_add_eq hadd_1
    refine ⟨hreq.imp u64_pos_iff.mp fun h => ?_, hreq_1.imp_right u64_pos_iff.mp, _, closeEff, s0₁, _, sFee,
      hsideEffQty, (minU_toNat _ _).trans ?_, ?_, hBlock, hTail⟩
    · have := UInt64.lt_iff_toNat_lt.mp h
      omega
    · rw [liqFeeExact, hmulDiv_2_1, hb, hmulDiv_2, e]
      rfl
    · exact ⟨hstack.mono (by omega), hframe.to_memStackOr hSp.2, hframe.slotEq⟩

/-- Shared liquidation rule body for `OpenPortfolioRuleDeltaWith.liquidation`. -/
abbrev LiqTxRulesBody (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) (post : SvmState) : Prop :=
  ∃ (dex mkt victim liqTok mint vault tokProg : AccountView)
    (slice : LeanSVM.ByteSlice) (prog : Ptr) (mode side : UInt8)
    (n reqQty rawB idx slot mid sf freshCtx : UInt64) (sIn sSettle sD4 sFresh : SvmState),
    LiqHead ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi)
      dex mkt victim liqTok mint vault tokProg slice prog mode side n rawB idx slot mid sf
      freshCtx sIn sSettle sD4 sFresh ∧
    reqQty = (if slice.len ≥ (2 : UInt64) + 8 then
      (serializeTxWithCpi c metas signers ix pid cpi).readU64 (slice.ptr + 2) else 0) ∧
    rawB = (Leg.read sIn (legPtrAt victim.dataPtr idx)).rawBasis ∧
    LiqExtras dex mkt victim liqTok mint vault tokProg prog mode side n reqQty rawB idx slot mid
      sf freshCtx sSettle sFresh post

theorem liquidateTransactionRules
    {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s → PFrame dex.dataPtr mkt.dataPtr victim.dataPtr)
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      reqQty = (if slice.len ≥ (2 : UInt64) + 8 then s.readU64 (slice.ptr + 2) else 0) ∧
      rawB = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis ∧
      LiqExtras dex mkt victim liqTok mint vault tokProg pid mode side n reqQty rawB slotIdx curSlot mid
        shortfall freshCtx sSettle sFresh sPost ∧
      0 < (if side = SIDE_LONG then (Market.read s (AccountView.dataPtr mkt)).oiLong
        else (Market.read s (AccountView.dataPtr mkt)).oiShort).toNat := by
  unfold Percolator.Core.TradeAndLiqOps.handleLiquidate at h
  obtain ⟨accounts, hParse, h⟩ := bind_pureM_ok (liqUnpack_pure input) h
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  dsimp only at h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts input) h
  obtain ⟨mode, hmode, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨hMode, h⟩ := bind_require_ok h
  obtain ⟨reqQty, hq, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  have qtyBinding : reqQty = (if slice.len ≥ (2 : UInt64) + 8 then s.readU64 (slice.ptr + 2) else 0) := by
    unfold loadOptU64 at hq
    split at hq
    · rename_i guard
      simpa only [ite_eq_left guard] using ((loadU64_ok_iff ..).mp hq).1
    · rename_i guard
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hq
      exact (ite_eq_right guard).symm
  obtain ⟨u0, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure _ _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP
  obtain ⟨u1, hMD, h⟩ := bind_pureM_ok (requireDexM_pure _ _ _) h
  obtain ⟨u2, hPD, h⟩ := bind_pureM_ok (requireDexP_pure _ _ _) h
  obtain ⟨u3, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨u4, hKN, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  replace h := bind_loadU8_ok h
  obtain ⟨hActive, h⟩ := bind_require_ok h
  peel h with curSlot sIn hClock
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hIn : Stk s sIn 40 := ⟨cm, cs⟩
  obtain ⟨u5, hOr, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, hMid, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨u6, hLM, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, hSide, h⟩ := bind_pureM_ok (PureM.loadU8 _ _) h
  obtain ⟨rawB, hRaw, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨hOpen, h⟩ := bind_require_ok h
  obtain ⟨oiV, hOiV, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨hLive, h⟩ := bind_require_ok h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  peel h with shortfall sSettle hSettle
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (cs.room_after (hSp.mono (by omega))) hSettle
  have hSpS : StackRoom sSettle 1952 := (cs.trans hStS).room_after (hSp.mono (by omega))
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
  svm_symexec +split h
  all_goals
    have hSetup : Stk sSettle sSettle₈ 48 := ⟨by svm_frame_close, hstack⟩
    have hSpD : StackRoom sSettle₈ 192 := StackStep.room_after (need := 192) (k := 48) (hSpS.mono (by omega)) hstack
    peel h with u13 sFresh hFresh
    obtain ⟨hlm, hls⟩ := checkAllLegsFreshLoop_stack _ _ _ 0 false (by simpa using hSpD) hFresh
    have hFr : Stk sSettle sFresh (48 + 192) := hSetup.trans ⟨hlm, by simpa using hls⟩
    have hStAll : StackStep s sFresh 336 := StackStep.mono' (hIn.2.trans (hStS.trans hFr.2)) (by omega)
    have hSpF : StackRoom sFresh 64 := StackStep.room_after (need := 64) (k := 336) (hSp.mono (by omega)) hStAll
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sSettle₈, sFresh, ?_, qtyBinding,
      ((loadU64_ok_iff ..).mp hRaw).1, ?_, ?_⟩
    · exact ⟨⟨hParse, hmode, hClock, hMid, hLoc, hSide, hSettle⟩, hn, hDMP, hMD, hPD, hVM, hKN,
        of_decide_eq_true hMode, hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, hIn,
        hSetup, hSpD, hFresh, hFr, hStAll, (LiqKeeps.of_stk pf hIn).trans (hKS.trans (LiqKeeps.of_stk pf hFr))⟩
    · exact openLiqPostFresh dex mkt victim liqTok mint vault tokProg _ _ _ _ _ _ _ _ _ _
        (liqTail dex mkt victim tokProg pid n shortfall mode side _ curSlot mid freshCtx slotIdx) hSpF pf.vm h
    · rw [← Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ h => h)]
      have hV := ((loadU64_ok_iff ..).mp hOiV).1
      have hPos := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLive)
      by_cases hl : side = SIDE_LONG
      all_goals simp only [hl, beq_iff_eq, ↓reduceIte] at hV ⊢
      all_goals rwa [hV] at hPos

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerTxRulesA."
end Percolator.Verify.AbstractOpenOwnerTxRulesA
