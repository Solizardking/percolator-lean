import Percolator.Verify.AbstractCoreLiveFrameVault
import Percolator.Verify.TypedCoreMarketIdTrade

/-!
Account-data framing for initialized foreign accounts and `Market.marketId` preservation
on live markets across the 4 CPI-free TradeAndLiqOps (`refreshLeg`, `clearDeadLeg`,
`claimResolved`, `trade`).
-/
namespace Percolator.Verify.AbstractCoreLiveFrameTrade

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractKernelInvPfl
  Percolator.Verify.TypedCoreMarketIdKernels
open Percolator.Verify.TypedCoreMarketIdLiq Percolator.Verify.TypedCoreMarketIdTrade
open Percolator.Verify.AbstractCoreLiveFrameVault

variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState}

private theorem slots_coreOpFrames {n : Nat} (b : TxSlotBundle c metas sg ix pid n)
    {slots : List (Fin n)} (hMem : MemStackOr b.sPre post (b.inDirtyDataSlots (slots.map Fin.val)))
    (hOwn : ∀ i ∈ slots, ∃ o, c.accts (b.key i) = some o ∧ o.owner = pid ∧
      ((b.nonDup i = true ∧ metaIsWritable metas (b.key i) = true ∧ KeepsMid (b.dataPtr i.val) b.sPre post) ∨
        o.data.size ≠ MktOff.size.toNat)) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  refine frames_of_dirty_owned (D := fun k => ∃ i ∈ slots, k = b.key i)
    (TypedSimpleWire.accountFrame_of_avoid b.hB hMem (SlotsAvoid.of_dirtyDataSlots fun i hi =>
      let ⟨j, hj, e⟩ := List.mem_map.mp hi
      ⟨j, hj, congrArg b.key (Fin.ext e.symm)⟩))
    (fun _ ⟨i, hi, hk⟩ _ ha => ?_) fun _ ⟨i, hi, hk⟩ m1 m2 h1 h2 l1 _ => ?_
  · obtain ⟨o, old, own, -⟩ := hOwn i hi
    exact Option.some.inj ((hk ▸ ha).symm.trans old) ▸ own
  · subst hk
    obtain ⟨o, old, -, ⟨nd, wr, hMid⟩ | hne⟩ := hOwn i hi
    · obtain rfl := Option.some.inj (old.symm.trans h1)
      have fits : Market.size.toNat ≤ o.data.size := Nat.le_of_eq l1.2.1.symm
      obtain ⟨m', hm', -, -, -, hR⟩ := Market.readBytes_commitTx b rfl hMem nd old fits wr
      obtain rfl := Option.some.inj (hm'.symm.trans h2)
      have hPre := Market.readBytes_eq_read_pre b nd (TypedSimpleWire.acct_eq b old ▸ fits)
      change (Market.readBytes m'.data).marketId = (Market.readBytes o.data).marketId
      rw [hR, hMid, ← hPre, TypedSimpleWire.acct_eq b old]
    · exact absurd (Option.some.inj (old.symm.trans h1) ▸ l1.2.1) hne

private theorem dmp_coreOpFrames (u : DMPCtx c metas sg ix pid)
    (hFoot : MemStackOr (u.b.sPreCpi hCpi) post (PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (hMid : KeepsMid (u.b.dataPtr 1) (u.b.sPreCpi hCpi) post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  have hDirty : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    hFoot.weaken fun _ hx => dmp_foot_dirty u hx
  refine slots_coreOpFrames u.b (slots := [0, 1, 2]) hDirty fun i hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨_, u.hD, u.ownD, .inr fun h => absurd (u.szD.symm.trans h) (by decide)⟩
  · exact ⟨_, u.hM, u.ownM, .inl ⟨u.hnd 1, u.wM,
      Eq.trans hMid (congrArg Market.marketId (dmp_mkt_mem (u.b.sPreCpi_mem hCpi) _))⟩⟩
  · exact ⟨_, u.hP, u.ownP, .inr fun h => absurd (u.szP.symm.trans h) (by decide)⟩

private theorem refreshLeg_frames (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  obtain ⟨u0, cert0⟩ := AbstractCoreLiveRefresh.refreshLeg_cert hB hRun
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB parse chk r1 r2
  have pf := u.pf
  refine dmp_coreOpFrames u cert0.1 ?_
  svm_peel_step h
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have hR0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi
    (k := 96) (by omega)
  obtain ⟨hClkM, hClkS⟩ := o13_clock (hR0.mono (by omega)) hClk
  have qClk := KeepsMid.of_memStackOr pf.vm hClkM fun _ _ hF => hF
  have hSp : StackRoom sC (40 + 8 + 8) := hClkS.room_after (need := 40 + 8 + 8) hR0
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  rw [AbstractLiqMode1Base.findLegLoop_pureM _ _ _ _ _ _ hFind] at h
  obtain ⟨hLt, h⟩ := SvmPeel.bind_require_ok h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (by simpa only [decide_eq_true_eq] using hLt)
  obtain ⟨_, sReq, hReq, h⟩ := (bind_ok_iff ..).mp h
  rw [AbstractLiqMode1Base.legRequireMarket_pure _ _ _ _ _ _ hReq] at h
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, sM, hk, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk
        have qM := KeepsMid.of_memStackOr pf.vm hstep.2.1 fun _ _ hF => hF
        svm_peel_all h
        exact qClk.trans (qM.trans (probeTail_mid pf hi h))
    · svm_peel_step h
      obtain ⟨_, s4, hSet, hFree⟩ := (bind_ok_iff ..).mp h
      exact qClk.trans (((settleAndRefreshLeg_idk pf hi slot false).run (fun _ => hSp) hSet).2.trans
        ((idk_freeLeg pf hi).run (fun k => absurd k (by omega)) hFree).2)

private theorem clearDeadLeg_frames (w : TypedWorld) (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    CoreOpFrames w.progId c (commitTx c metas sg post) := by
  obtain ⟨u0, -, -, -, -, cert0⟩ := AbstractTradeWire1.handleClearDeadLeg_core_spec w hB hRun
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB parse chk r1 r2
  have pf := u.pf
  refine dmp_coreOpFrames u cert0.1 ?_
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
    (k := 2048) (by omega)
  svm_peel_step h
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hClkM, hClkS⟩ := o13_clock (room.mono (by omega)) hClk
  have qClk := KeepsMid.of_memStackOr pf.vm hClkM fun _ _ hF => hF
  svm_peel_all h
  obtain ⟨idx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  rw [AbstractLiqMode1Base.findLegLoop_pureM _ _ _ _ _ _ hFind] at h
  obtain ⟨hLt, h⟩ := SvmPeel.bind_require_ok h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (by simpa only [decide_eq_true_eq] using hLt)
  obtain ⟨_, sReq, hReq, h⟩ := (bind_ok_iff ..).mp h
  rw [AbstractLiqMode1Base.legRequireMarket_pure _ _ _ _ _ _ hReq] at h
  svm_peel_all h
  obtain ⟨_, sSet, hSet, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stS, qS⟩ := (settleAndRefreshLeg_idk pf hi slot true).run
    (fun _ => o13_room room hClkS (by omega)) hSet
  obtain ⟨sFr, hFrM, hFrS, hRest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (o13_room room (hClkS.trans stS) (by omega)) h
  have qFr := KeepsMid.of_memStackOr pf.vm hFrM fun _ _ hF => hF
  exact ((qClk.trans qS).trans qFr).trans
    (clearTail_mid pf hi (o13_room room ((hClkS.trans stS).trans hFrS) (by omega)) hRest)
private theorem claimResolved_frames (w : TypedWorld) (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    CoreOpFrames w.progId c (commitTx c metas sg post) := by
  obtain ⟨u0, cert0⟩ := AbstractTradeWire1.handleClaimResolved_cert w hB hRun
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB parse chk r1 r2
  have pf := u.pf
  refine dmp_coreOpFrames u cert0.1 ?_
  svm_peel_all h
  obtain ⟨idx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  rw [AbstractLiqMode1Base.findLegLoop_pureM _ _ _ _ _ _ hFind] at h
  obtain ⟨hLt, h⟩ := SvmPeel.bind_require_ok h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (by simpa only [decide_eq_true_eq] using hLt)
  obtain ⟨_, sReq, hReq, h⟩ := (bind_ok_iff ..).mp h
  rw [AbstractLiqMode1Base.legRequireMarket_pure _ _ _ _ _ _ hReq] at h
  svm_peel_all h
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  · svm_peel_step h
    exact claimTail_mid pf hi h
  · obtain ⟨pay, st, hPay, h⟩ := (bind_ok_iff ..).mp h
    have hSp := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
      (k := 8) (by omega)
    exact (KeepsMid.of_memStackOr pf.vm (mulDiv64_step hSp hPay).2.2.2.1 fun _ _ hF => hF).trans
      (claimTail_mid pf hi h)

private theorem trade_frames (w : TypedWorld) (hB : AgaveTxBounds c metas sg ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    CoreOpFrames w.progId c (commitTx c metas sg post) := by
  obtain ⟨len, sMid, args, dex, market, left, right, -, -, hMem0, hSt, -, hBody⟩ :=
    handleTrade_unpacked w.progId hB hRun
  obtain ⟨_, _, -, -, -, -, body⟩ := handleTrade_core_spec w hB hRun
  have qf := dataSlots_frame dex market left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have room : MathSpecs.StackRoom sMid 3368 :=
    ⟨Nat.le_trans (by decide : 3368 ≤ STACK_MEM_HI.toNat - 88) hSt.1, Nat.le_trans hSt.2 (Nat.le_refl _)⟩
  have hMid := (KeepsMid.of_memStackOr qf.pfL.vm (hMem0.to_memStackOr (Nat.le_refl _)) fun _ _ hF => hF).trans
    (hBody.elim (tradeNettedCore_mid qf room) fun h => (tradeCore_mid qf (room.mono (by decide)) h).2)
  refine slots_coreOpFrames (fullBundle hB w.progId)
    (slots := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩])
    ((body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex market left right)) fun i hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨_, dex.old, dex.is.1, .inr fun h => absurd (dex.is.2.1.symm.trans h) (by decide)⟩
  · exact ⟨_, market.old, market.is.1, .inl ⟨market.nd, market.wr, hMid⟩⟩
  · exact ⟨_, left.old, left.is.1, .inr fun h => absurd (left.is.2.1.symm.trans h) (by decide)⟩
  · exact ⟨_, right.old, right.is.1, .inr fun h => absurd (right.is.2.1.symm.trans h) (by decide)⟩

/-- All 4 CPI-free TradeAndLiqOps satisfy `CoreOpFrames`. -/
theorem cpiFreeTrade_coreOpFrames (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (op : LiveOp) (hScope : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved, .trade])
    (hB : AgaveTxBounds c metas sg ix)
    (hRun : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    CoreOpFrames w.progId c (commitTx c metas sg post) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hScope
  rcases hScope with rfl | rfl | rfl | rfl
  · exact refreshLeg_frames hB hRun
  · exact clearDeadLeg_frames w hB hRun
  · exact claimResolved_frames w hB hRun
  · exact trade_frames w hB hRun

end Percolator.Verify.AbstractCoreLiveFrameTrade
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveFrameTrade."
