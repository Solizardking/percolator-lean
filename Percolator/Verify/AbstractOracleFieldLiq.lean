/- Liquidation margin-trigger (`trigger`, `trigger_marginFloor`) and Op 12 (`keep_liquidate`). -/
import Percolator.Verify.AbstractOpenStepSettleMm
import Percolator.Verify.TypedLiqSettleSpec
import Percolator.Verify.AbstractLiqFeeCpi
import Percolator.Verify.AbstractOracleFieldTrade

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator TypedAccounts Core Core.Kernels Core.Kernels.Specs
open Percolator.Verify TypedChainComposition AbstractCoreExactRules
  AbstractLiqMode1Base TypedLiqPhases AbstractTradeWire1
open AbstractTradeWire2 AbstractOracleFieldIdK AbstractOracleFieldSimpleOps
  AbstractOracleFieldTrade AbstractCoreLiveInsBuf
open AbstractCoreLiveClaim AbstractCoreLiveTradeCore AbstractCoreLiveLiqEffects
namespace Percolator.Verify.AbstractOracleFieldLiq

abbrev leg (s : SvmState) (p i : Ptr) : Leg := Leg.read s (legPtrAt p i)
def mm (s : SvmState) (m p i : Ptr) : Nat := newMarginNat (leg s p i) (Market.read s m) (Market.read s m).mmBps
def equity (s : SvmState) (p i : Ptr) : Nat := (PortfolioHeader.read s p).capital.toNat +
  (leg s p i).lockedMm.toNat + (leg s p i).posPnl.toNat
def ValidLiq (input : Ptr) (s : SvmState) : Prop := ∀ d m p l a v g sl id, TradeAndLiqOps.LiquidateBaseAccs.unpack
  input s = .ok (d, m, p, l, a, v, g, sl, id) s → checkDMP d m p id s = .ok () s → PFrame d.dataPtr m.dataPtr p.dataPtr
theorem synced {s t : SvmState} {d m p i cur : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : syncLegMargins m p i cur s = .ok () t) : (leg t p i).cachedMm.toNat = mm t m p i := by
  obtain ⟨_, _, hMm, _, ctx, _, _, _⟩ := syncLegMargins_spec pf hi cur s t rfl rfl rfl rfl room run
  simp only [mm, leg, ctx.rl, ctx.rm]
  exact hMm
theorem tail {s t : SvmState} {d m p i cur pp z sf : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 48)
    (run : (realizeWinnerPnl d m p pp >>= fun pnl => storeU64 (legPtrAt p i) Leg.posPnlOff pnl >>= fun _ =>
      syncLegMargins m p i cur >>= fun _ => pure z) s = .ok sf t) : (leg t p i).cachedMm.toNat = mm t m p i :=
  let ⟨_, _, hRwp, h1⟩ := (bind_ok_iff ..).mp run
  let ⟨_, _, hSt, h2⟩ := (bind_ok_iff ..).mp h1
  let ⟨_, _, hSync, hPure⟩ := (bind_ok_iff ..).mp h2
  (pure_ok_iff ..).mp hPure |>.2 ▸ synced pf hi (StackRoom.of_sp_eq (StackStep.room_after room
    (TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p pp (room.mono (by decide)) hRwp)) (storeU64_sp hSt)) hSync
private theorem newMarginNat_congr' {L1 L2 : Leg} {M1 M2 : Market} (hs : L1.side = L2.side)
    (hr : L1.rawBasis = L2.rawBasis) (hm : TypedLiqPartialBase.MarginFieldsEq M1 M2) :
    newMarginNat L1 M1 M1.mmBps = newMarginNat L2 M2 M2.mmBps := by
  unfold newMarginNat marginAdlFloorNat effNat
  rw [hs, hr, hm.oiLong, hm.oiShort, hm.rawBasisLong, hm.rawBasisShort, hm.markPrice, hm.mmBps, hm.minMm]
theorem settled {s t : SvmState} {d m p i cur sf : Ptr} {ab : Bool} (pf : PFrame d m p) (hi : i.toNat < 8)
    (room : StackRoom s 56) (run : settleAndRefreshLeg d m p i cur ab s = .ok sf t) :
    (leg t p i).cachedMm.toNat = mm t m p i :=
  let h2 := TypedLiqSettleSpec.settleAndRefreshLeg_margin_and_settled pf hi room run
  (AbstractOpenStepSettleMm.settleAndRefreshLeg_cachedMm pf hi room run).1.trans
    (newMarginNat_congr' h2.2.1.symm h2.2.2.1.symm h2.1)
theorem plain (M : Market) (L : Leg) (pos : 0 < effNat L M) (clean : adlDustNat (effNat L M) (if L.side = SIDE_LONG then
      M.oiLong else M.oiShort).toNat (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat = 0) :
    newMarginNat L M M.mmBps = marginFloorNat (effNat L M) M.markPrice.toNat M.mmBps.toNat M.minMm.toNat := by
  unfold newMarginNat marginAdlFloorNat marginFloorNat
  simp only [ite_eq_right (show effNat L M ≠ 0 by omega), clean, Nat.add_zero]
  split
  case isTrue h => exact absurd h.2 (Nat.not_lt_of_ge (Nat.le_max_left _ _))
  case isFalse => rfl
theorem trigger {s t : SvmState} {input : Ptr} (room : StackRoom s 2048) (valid : ValidLiq input s)
    (run : TradeAndLiqOps.handleLiquidate input s = .ok () t) : ∃ d m p l a v g sl id mode side n raw i cur mid sf ctx
      r u y z, LiqHead input s d m p l a v g sl id mode side n raw i cur mid sf ctx r u y z ∧ (0 < sf.toNat ∨
      equity u p.dataPtr i < mm u m.dataPtr p.dataPtr i) :=
  let ⟨d, m, p, l, a, v, g, sl, id, mode, side, n, _, raw, i, cur, mid, sf, ctx, r, u, y, z, hH, hE, _⟩ :=
    handleLiquidate_trigger_and_exact_fee room valid run
  ⟨d, m, p, l, a, v, g, sl, id, mode, side, n, raw, i, cur, mid, sf, ctx, r, u, y, z, hH, hE.1.elim Or.inl fun h =>
    Or.inr ((settled (valid d m p l a v g sl id hH.1.1 hH.2.2.1) hH.2.2.2.2.2.2.2.2.1 (StackStep.room_after
      (room.mono (by decide)) hH.2.2.2.2.2.2.2.2.2.2.2.2.1.2) hH.1.2.2.2.2.2.2) ▸ h)⟩
theorem trigger_marginFloor {s t : SvmState} {input : Ptr} (room : StackRoom s 2048) (valid : ValidLiq input s)
    (run : TradeAndLiqOps.handleLiquidate input s = .ok () t) : ∃ d m p l a v g sl id mode side n raw i cur mid sf ctx
      r u y z, LiqHead input s d m p l a v g sl id mode side n raw i cur mid sf ctx r u y z ∧ (sf.toNat = 0 →
      0 < effNat (leg u p.dataPtr i) (Market.read u m.dataPtr) → adlDustNat (effNat (leg u p.dataPtr i) (Market.read u
        m.dataPtr)) (if (leg u p.dataPtr i).side = SIDE_LONG then (Market.read u m.dataPtr).oiLong else
        (Market.read u m.dataPtr).oiShort).toNat (if (leg u p.dataPtr i).side = SIDE_LONG then (Market.read u
        m.dataPtr).rawBasisLong else (Market.read u m.dataPtr).rawBasisShort).toNat = 0 →
      equity u p.dataPtr i < marginFloorNat (effNat (leg u p.dataPtr i) (Market.read u m.dataPtr)) (Market.read u
        m.dataPtr).markPrice.toNat (Market.read u m.dataPtr).mmBps.toNat (Market.read u m.dataPtr).minMm.toNat) :=
  let ⟨d, m, p, l, a, v, g, sl, id, mode, side, n, raw, i, cur, mid, sf, ctx, r, u, y, z, hH, hT⟩ :=
    trigger room valid run
  ⟨d, m, p, l, a, v, g, sl, id, mode, side, n, raw, i, cur, mid, sf, ctx, r, u, y, z, hH, fun _ hPos hC =>
    hT.elim (fun h => by omega) fun hLt => (plain (Market.read u m.dataPtr) (leg u p.dataPtr i) hPos hC) ▸ hLt⟩
theorem mode1Rest_qoracle {dex mkt pfl lq d m p l} (pf : PFrame d m p) (pfL : PFrame d m l) (hdEq : AccountView.dataPtr
    dex = d) (hmEq : AccountView.dataPtr mkt = m) (hpEq : AccountView.dataPtr pfl = p) (hlEq : AccountView.dataPtr lq =
    l) {slotIdx : UInt64} (hi : slotIdx.toNat < 8) {side rawClose curSlot mid freshCtx oi s t} (room : StackRoom s
    456) (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi s = .ok () t) : QOracle m s t := by
  unfold mode1Rest debitFreeK at h
  rw [hdEq, hmEq, hpEq, hlEq] at h
  obtain ⟨liqSlot, s1, hAlloc, h⟩ := (bind_ok_iff ..).mp (bind_require_ok h).2
  obtain ⟨hLiqLt, -, -, -, -, hAllocMem, hAllocSp, -⟩ :=
    AbstractTradeWire3.findOrAllocLegSlot_pres pfL (AccountView.keyPtr mkt) mid hAlloc
  have room1 : StackRoom s1 456 := room.of_sp_eq hAllocSp
  svm_peel_all h
  obtain ⟨_, s2, hSet, h⟩ := (bind_ok_iff ..).mp h
  have hQ2 := IdK.run (settle_oracle_idk pfL hLiqLt curSlot false) (fun _ => room1.mono (by omega)) hSet
  have room2 : StackRoom s2 400 := StackStep.room_after (room1.mono (by omega)) hQ2.1
  obtain ⟨_, s3, hCred, h⟩ := (bind_ok_iff ..).mp h
  have hQ3 := IdK.run (credit_oracle_idk pfL hLiqLt) (fun _ => room2.mono (by omega)) hCred
  have room3 : StackRoom s3 360 := StackStep.room_after (room2.mono (by omega)) hQ3.1
  obtain ⟨_, s4, hIm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hImMem, hImSt⟩ := requirePortfolioIm_stack l freshCtx curSlot (room3.mono (by decide)) hIm
  obtain ⟨_, s5, hDeb, hFree⟩ := (bind_ok_iff ..).mp h
  exact fun x hx => ((IdK.run (freeLegIfEmpty_oracle_idk pf hi) (fun hk => absurd hk (by omega)) hFree).2 x hx).trans
    (((IdK.run (debit_oracle_idk pf hi) (fun _ => (StackStep.room_after (need := 40) (room3.mono (by decide))
      hImSt).mono (by omega)) hDeb).2 x hx).trans ((QOracle.of_stackOnly pf.vm hImMem x hx).trans ((hQ3.2 x hx).trans
      ((hQ2.2 x hx).trans (QOracle.of_memBelowSpOr pf.vm room.2 hAllocMem
        (fun _ hx => rOracle_disj_span pf.vm pfL.mp hx) x hx)))))
theorem keep_liquidate (w : TypedWorld) : Keeps w .liquidate := fun c _ (.live _ _ metas sg ix hCpi sPost hB hPol _ _
      hRun _) => by
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi (k := 2048) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, mode, side, _, _, _, slotIdx, curSlot, _, _, _, sIn, sSettle, _, hP⟩ :=
    liq_prefix_state hSp0 (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm
      hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -, liqFee, sFeeIn, sFee,
    hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 128 := StackStep.room_after (need := 128) (k := 40) (hSp0.mono (by omega)) hIn.2
  obtain ⟨c2, -, _⟩ := o13_settle_cert pf hi (hSpIn.mono (by omega))
    ((findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)) hSettle
  have hMem0 : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := TypedLiqId.pfl_read_frame pf hMem0 (fun _ _ h => h)
  have hCertIn := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem0)
  have hRoomIn := StackStep.room_after (need := 448 + 456) (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  have hFeeOut := AbstractLiqFeeCpi.liqFeeBlock_dmp_preserve b accounts pf hnd hPol w.hProgNe2022 hVM hi (congrArg
    PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hLe (hCertIn.1.weaken fun _ =>
    pflFoot_inDirty b hnd accounts) hMP hRoomIn hFeeBlk
  have hds53 : ∀ j ∈ ([5, 3] : List Nat), j = 3 ∨ j = 5 := fun j h => (by simpa using h : j = 5 ∨ j = 3).symm
  suffices hTailRes : ∃ (ex : List Nat), MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ ex)) ∧ (∀ j ∈ ex, j = 7) ∧
      (∀ j (hj : j < metas.length), j ∈ ex → ∀ a, c.accts (metas[j]'hj).key = some a → ¬ IsMktAcct w.progId a) ∧
      QOracle (b.dataPtr 1) sFee sPost by
    obtain ⟨ex, tail, ex7, exNotMkt, hQTail⟩ := hTailRes
    refine frozen_of_dirty w (n := 7) (by decide) b ([0, 1, 2] ++ ex) [5, 3] (hnd 1) accounts.wM accounts.hM
      accounts.szM ((hFeeOut.feeFoot.trans tail).weaken fun _ h => h.elim (Or.imp_left (Or.imp_left
        fun ⟨j, hj, m, n, s⟩ => ⟨j, hj, List.mem_append_left _ m, n, s⟩)) (Or.inl ∘ Or.inl))
      ((QOracle.toEq pf.vm fun x hx => (QOracle.of_stackOnly pf.vm hMem0 x hx).trans ((IdK.run (settle_oracle_idk pf hi
        curSlot (mode == 0)) (fun _ => hSpIn.mono (by omega)) hSettle).2 x hx |>.trans (QOracle.of_stackOnly pf.vm hIn.1
        x hx))).trans ((congrArg (fun M => MarketOracleFieldsEq (Market.read sFeeIn (b.dataPtr 1)) M) hFeeOut.mktEq).mpr
        (MarketOracleFieldsEq.refl _) |>.trans (QOracle.toEq pf.vm hQTail))) (fun j hj mem ne a ha hma =>
        (List.mem_append.mp mem).elim (fun h012 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h012
          rcases h012 with rfl | rfl | rfl
          · exact absurd ((Option.some.inj (ha.symm.trans accounts.hD) ▸ hma.2.1).symm.trans accounts.szD) (by decide)
          · exact absurd rfl ne
          · exact absurd ((Option.some.inj (ha.symm.trans accounts.hP) ▸ hma.2.1).symm.trans accounts.szP) (by decide))
        fun hex => exNotMkt j hj hex a ha hma) (fun j hj => (hds53 j hj).elim (fun h => h ▸ by decide) (fun h => h ▸
      by decide)) fun j hjDs a b' ha hma hb =>
      let ⟨_, lookup, data⟩ := fee_token_slot_keep accounts pf hnd hPol hi hRoomIn hCertIn
        (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hMP hLe hVM hFeeBlk j
        ((hds53 j.val hjDs).imp Fin.ext Fin.ext) a ha ⟨hma.1, hma.2.1, hma.2.2⟩ fun _ hx => mem_clean (ds1 := [])
          (tail.weaken fun _ => Or.inl ∘ Or.inl) (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun
          (Or.inl fun hm => (List.mem_append.mp hm).elim (fun h => (hds53 j.val hjDs).elim (fun h3 => absurd (h3 ▸ h)
            (by decide)) (fun h5 => absurd (h5 ▸ h) (by decide))) fun hex =>
            absurd (ex7 j.val hex ▸ hds53 j.val hjDs) (by decide)) (Nat.le_refl _) hx
      mktEq_of_data_eq (Option.some.inj (hb.symm.trans lookup) ▸ data)
  · by_cases hm1 : mode = 1
    · subst hm1
      obtain ⟨hn9, lq, _, hlq, _, hG, _, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
      obtain ⟨b8, rfl, ts⟩ := TypedLiqEnv4.takeover_accounts b.hB hCpi b hnd (AbstractLiqFeeCpi.agree6_of_feeFoot hnd
        hds53 hFeeOut.feeFoot) (b.slot_hdr_info_of_unchanged (hnd 0) fun _ hx => (mem_clean hFeeOut.feeFoot
          (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup (0 : Fin 7) (hnd 0)) (fun h => absurd (hds53 0 h)
            (by decide)) (Or.inr rfl) (Nat.le_add_right 88 _) hx).symm).1 hN hn9 pf (size_le accounts.hD
        accounts.szD) (size_le accounts.hM accounts.szM) (size_le accounts.hP accounts.szP) hlq hG
      obtain ⟨oQ, eQ, typed, -, -⟩ := ts.account
      obtain ⟨hU2, -, -, -, -⟩ := TypedLiqId.mode1_rest pf hi ts.frame hFeeOut.roomFee rest
      let victim {x : Ptr} (h : AbstractKernelInvPfl.PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
          DirtyData b [0, 1, 2, 7] x := let ⟨j, hj, m, nj, lo, hi'⟩ := dirty_lift (pflFoot_inDirty b hnd accounts h)
        ⟨j, hj, List.mem_append_left [7] m, nj, lo, hi'⟩
      have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typed.2.1
      refine ⟨[7], hU2.2.2.2.weaken fun x hx => hx.elim victim fun h => h.elim (victim ∘ Or.inl) fun h =>
          h.elim (victim ∘ Or.inr ∘ Or.inl) (span7_dirty b8 ts.canonical (AgaveAuto.acctOrEmpty_eq_of_lookup eQ ▸ zQ)),
        fun _ => List.mem_singleton.mp, fun _ _ mem _ ha hma => by
          have hj7 := List.mem_singleton.mp mem
          subst hj7
          exact not_mkt_of_pflSize (Option.some.inj (ha.symm.trans eQ) ▸ zQ) hma,
        mode1Rest_qoracle pf ts.frame.pf rfl rfl rfl rfl hi hFeeOut.roomFee rest⟩
    · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
      obtain ⟨-, -, tMem, -, -⟩ := TypedLiqId.mode0_id_frame_gsum pf hi side _ curSlot (hFeeOut.roomFee.mono (by omega))
        hTail
      exact ⟨[], tMem.weaken fun x h => dirty_lift (pflFoot_inDirty b hnd accounts h), nofun, nofun,
        (IdK.run (mode0Phase_oracle_idk pf hi side _ curSlot) (fun _ => hFeeOut.roomFee.mono (by omega)) hTail).2⟩
end Percolator.Verify.AbstractOracleFieldLiq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleFieldLiq."
