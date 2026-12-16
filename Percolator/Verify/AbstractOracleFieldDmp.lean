/- Oracle-field preservation for `closeAccount` and DMP handlers (`claimResolved`, `clearDeadLeg`, `refreshLeg`). -/
import Percolator.Verify.AbstractOracleFieldTrade

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator TypedAccounts Core Core.Kernels Core.Kernels.Specs
open Percolator.Verify TypedChainComposition AbstractCoreLiveInsBuf AbstractCoreLiveClaim AbstractCoreLiveTradeCore
open AbstractTradeWire1 AbstractTradeWire2 AbstractOracleFieldIdK AbstractOracleFieldSimpleOps AbstractOracleFieldTrade
namespace Percolator.Verify.AbstractOracleFieldDmp

theorem dmp_frozen_of_oracleEq (w : TypedWorld) {c ms sg ix hCpi sPost} (u : DMPCtx c ms sg ix w.progId)
    (hFoot : MemStackOr (serializeTxWithCpi c ms sg ix w.progId hCpi) sPost (AbstractKernelInvPfl.PflFoot (u.b.dataPtr 0)
      (u.b.dataPtr 1) (u.b.dataPtr 2))) (hEq : MarketOracleFieldsEq (Market.read (serializeTxWithCpi c ms sg ix w.progId
      hCpi) (u.b.dataPtr 1)) (Market.read sPost (u.b.dataPtr 1))) : Frozen w c (commitTx c ms sg sPost) :=
  frozen_of_dirty w (n := 3) (by decide) u.b [0, 1, 2] [] (u.hnd 1) u.wM u.hM u.szM (MemStackOr.weaken (fun _ h =>
    Or.inl (Or.inl (dirty_liftN (dmp_foot_dirty u h)))) hFoot) hEq (fun _ _ mem ne a ha hma => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact absurd ((Option.some.inj (ha.symm.trans u.hD) ▸ hma.2.1).symm.trans u.szD) (by decide)
      · exact absurd rfl ne
      · exact absurd ((Option.some.inj (ha.symm.trans u.hP) ▸ hma.2.1).symm.trans u.szP) (by decide)) nofun nofun
theorem keep_closeAccount (w : TypedWorld) : Keeps w .closeAccount :=
  fun c _ (.live _ _ metas signers ix _ sPost bounds _ _ _ run _) k a m2 ha _ _ hb hmb => by
  obtain ⟨t, defaultRun, committed⟩ := TypedSimpleWire.simple_default_run (o := .closeAccount) (by simp) run
  obtain ⟨b, -, ne, -, hWrt, wj, hOwnPre, closeSize, size, hSzVal, -, hRun⟩ :=
    AbstractSimpleSpecs.closeAccount_effect bounds defaultRun
  have fit4 : 4 ≤ closeSize.toNat := size.elim (· ▸ by decide) (· ▸ by decide)
  have hs : (b.tx.acct 0).data.size = closeSize.toNat := (hSzVal ▸ (show (b.tx.sPre.readU64 (b.tx.slotPtr 0 +
    ABI.accDataLenOffset)).toNat = (b.tx.acct 0).data.size from AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx)
    (i := 0) (dirty := []) (s := b.tx.sPre) (MemStackOr.refl _ _) b.acc_nonDup)).symm
  obtain ⟨_, mid, hFr0, hLam, magic⟩ := AbstractSimpleSpecs.closeTail b.tx b.acc_nonDup b.dest_canon_nonDup
    (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) hWrt wj hSzVal (Nat.le_of_eq hs.symm) fit4
    b.dest_canon_key hRun
  let keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) : t.mem x = mid.mem x :=
    let sep {j : Fin 3} (hj : b.tx.nonDup j = true) := TypedSimpleWire.lamports_avoid b.tx hj (D := fun _ => False) 0
      (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 b.acc_nonDup) id x hx
    hLam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) (inSlotHeaderOrData_ge_accLo
      (b.tx.slot_info b.acc_nonDup).1 (b.tx.slot_info b.acc_nonDup).2.1 hx)), not_or.mpr
      ⟨sep b.dest_canon_nonDup, sep b.acc_nonDup⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots hFr0 b.acc_nonDup
  have valid := FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) b.acc_nonDup
  obtain ⟨aPost, haPost, hPostOwn, hPostSz, _, _, _, hPostU32, _⟩ := b.tx.commitTx_dirty_readback _ (i := 0)
    b.acc_nonDup (AbstractVaultSpecs.present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)) hWrt
    (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32) (by decide) x hx).symm))
    fun x hx => (keep (.inr (.inl hx))).trans ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid) (Nat.le_trans
    (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq b.acc_nonDup hSzVal).2)) fun x hx =>
    keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (hs ▸ fit4) _)⟩))).trans magic
  obtain ⟨_, lookup, _, data, _⟩ := (AgaveAuto.accountFrame_of_avoid bounds rfl (hFr0.trans_union hLam)
    ((AgaveAuto.SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union ((TypedSimpleWire.lamports_avoid b.tx
      b.dest_canon_nonDup).union (TypedSimpleWire.lamports_avoid b.tx b.acc_nonDup)))).present k a (fun same =>
    absurd (hmb.2.2.symm.trans ((Option.some.inj ((committed ▸ haPost).symm.trans (same ▸ hb))) ▸ (⟨hPostOwn.trans
      hOwnPre, hPostSz ▸ hs ▸ fit4, (hPostU32 0 (hs ▸ fit4)).trans ((show _ + UInt64.ofNat 0 = _ from u64_add_0 _) ▸
      hm)⟩ : IsRetiredAcct w.progId aPost).2.2)) (by decide)) ha
  exact mktEq_of_data_eq (Option.some.inj (hb.symm.trans (committed ▸ lookup)) ▸ data)
private theorem claimResolved_body_qoracle {d m p idx : Ptr} (pf : PFrame d m p) (hi : idx.toNat < 8)
    {s post : SvmState} (room : StackRoom s 40) (hRun : (do
      let pp ← Leg.get_posPnl (legPtrAt p idx)
      let num ← Market.get_resolvedNum m
      let den ← Market.get_resolvedDen m
      let pay ← if den == 0 || pp == 0 then pure 0 else LeanSVM.Math.mulDiv64 pp num den
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p idx) 0
      freeLegIfEmpty p idx
      sweepResolvedDust d m) s = .ok () post) : MarketOracleFieldsEq (Market.read s m) (Market.read post m) :=
  QOracle.toEq pf.vm (IdK.run (by
    show IdK (QOracle m) 40 _
    idkF OFrame.ofFrame (pf.leg hi) | Leg.get_posPnl Market.get_resolvedNum Market.get_resolvedDen
      Market.sub_realizedPool Dex.sub_totalResidual PortfolioHeader.add_capital Dex.add_totalCapital
      Market.sub_totalPosPnl Leg.set_posPnl => repeat (first
        | we freeLegIfEmpty_oracle_idk pf hi | we sweep_oracle_idk pf | we IdK.mulDiv64 c _ _ _ | ikOs | dsimp only))
    (fun _ => room) hRun).2
theorem keep_claimResolved (w : TypedWorld) : Keeps w .claimResolved :=
  fun c _ (.live _ _ metas sg ix hCpi sPost hB _ _ _ hRun _) => by
  obtain ⟨_, cert⟩ := handleClaimResolved_cert w hB hRun
  obtain ⟨u, _, -, hi, -, hBody⟩ := claimResolved_prefix hB hRun
  exact dmp_frozen_of_oracleEq w u cert.1 (claimResolved_body_qoracle u.pf hi
    (TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi (k := 40) (by omega)) hBody)
private theorem o13Rest_qoracle {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot rawB : UInt64) (side : UInt8) (wd : Bool) {s post : SvmState} (hSp : StackRoom s 64)
    (h : o13Rest m p i curSlot rawB side wd s = .ok () post) : QOracle m s post := by
  have hTail : IdK (QOracle m) 44 (Leg.set_side (legPtrAt p i) SIDE_FLAT >>= fun _ => Leg.set_rawBasis (legPtrAt p i)
      0 >>= fun _ => Market.sub_activeLegs m 1 >>= fun _ => syncLegMargins m p i curSlot >>= fun _ =>
      freeLegIfEmpty p i) := by idkF OFrame.ofFrame (pf.leg hi) | Leg.set_side Leg.set_rawBasis Market.sub_activeLegs =>
    repeat (first | we sync_oracle_idk pf hi curSlot | we freeLegIfEmpty_oracle_idk pf hi | ikOs | dsimp only)
  let go (b : Bool) (h1 : ((if b then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
      Market.adlLongOff rawB wd else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
      Market.adlShortOff rawB wd) >>= fun _ => _) s = .ok () post) : QOracle m s post :=
    let ⟨_, _, hc, hr⟩ := (bind_ok_iff ..).mp h1
    let r1 := IdK.run (close_oracle_idk pf b rawB wd) (fun _ => hSp.mono (by omega)) hc
    fun x hx => ((IdK.run hTail (fun _ => StackStep.room_after (hSp.mono (by omega)) r1.1) hr).2 x hx).trans (r1.2 x hx)
  unfold o13Rest at h
  exact (dmp_ifRun h).elim (fun ⟨_, h1⟩ => go true h1) (fun ⟨_, h1⟩ => go false h1)
set_option hygiene false in
local macro "o13Head" op:ident " => " step:tactic : tactic => `(tactic| (
  unfold LiveOp.handler $op at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi (k := 2048) (by omega)
  svm_peel_step h
  obtain ⟨curSlot, sc, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hClkM, hClkS⟩ := o13_clock (hSp0.mono (by omega)) hClk
  $step
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hsF, _⟩ := findLegLoop_spec (h := hFind)
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  unfold Leg.require_market at h))
theorem keep_clearDeadLeg (w : TypedWorld) : Keeps w .clearDeadLeg := fun c _ hStep => by
  cases hStep with | live _ _ metas sg ix hCpi sPost hB _ _ _ hRun _ =>
    obtain ⟨_, -, -, -, -, cert⟩ := handleClearDeadLeg_core_spec w hB hRun
    o13Head Core.TradeAndLiqOps.handleClearDeadLeg => svm_peel_step h
    svm_peel_all h
    obtain ⟨_, s2, hSettle, h⟩ := (bind_ok_iff ..).mp h
    have hSet := IdK.run (settle_oracle_idk u.pf hi curSlot true) (fun _ => (o13_room hSp0 hClkS (need := 1960)
      (by omega)).mono (by omega)) hSettle
    obtain ⟨s3, hm3, hst3, hRest⟩ := o13_fresh_branch u.pf (input := ACC_MEM_LO) (mkt := u.b.slotPtr 1)
      (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr) (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot :=
      curSlot) ((o13_room hSp0 (hClkS.trans hSet.1) (need := 1800) (by omega)).mono (by omega)) h
    exact dmp_frozen_of_oracleEq w u cert.1 (QOracle.toEq u.pf.vm fun x hx => ((o13Rest_qoracle u.pf hi curSlot _ _ _
      (o13_room hSp0 ((hClkS.trans hSet.1).trans hst3) (need := 64) (by omega)) hRest) x hx).trans
      ((QOracle.of_stackOnly u.pf.vm hm3 x hx).trans ((hSet.2 x hx).trans (QOracle.of_stackOnly u.pf.vm hClkM x hx))))
private theorem refreshLeg_bankrupt_qoracle {d m p : Ptr} (pf : PFrame d m p) {slotIdx curSlot : UInt64}
    (hi : slotIdx.toNat < 8) {sM sPost : SvmState} (hSp1 : StackRoom sM 64)
    (h : (Leg.set_bankruptMark (legPtrAt p slotIdx) 1 >>= fun _ => Leg.set_lastRefreshSlot (legPtrAt p slotIdx)
      curSlot) sM = .ok () sPost) : QOracle m sM sPost := (IdK.run (by
    show IdK (QOracle m) 8 _
    idkF OFrame.ofFrame (pf.leg hi) | Leg.set_bankruptMark Leg.set_lastRefreshSlot =>
      repeat (first | ikOs | dsimp only)) (fun _ => hSp1.mono (by omega)) h).2
theorem keep_refreshLeg (w : TypedWorld) : Keeps w .refreshLeg := fun c _ hStep => by
  cases hStep with | live _ _ metas sg ix hCpi sPost hB _ _ _ hRun _ =>
    obtain ⟨_, cert⟩ := handleRefreshLeg_cert w hB hRun
    o13Head Core.TradeAndLiqOps.handleRefreshLeg => (have hSp1 := o13_room hSp0 hClkS (need := 1960) (by omega)
                                                     svm_peel_all h)
    svm_peel_step h
    have hQRest : QOracle (u.b.dataPtr 1) sc sPost := by
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        svm_peel_step h
        rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
        · svm_peel_step h
          rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
          all_goals
            svm_peel_step h
            obtain ⟨_, sM, hk, h⟩ := (bind_ok_iff ..).mp h
            obtain ⟨-, hst⟩ := mulDiv64CeilSat_spec (by decide) (hSp1.mono (by omega)) hk
            svm_peel_all h
            exact fun x hx => (refreshLeg_bankrupt_qoracle u.pf hi (StackStep.room_after (need := 64) (hSp1.mono
              (by omega)) hst.1) h x hx).trans (QOracle.of_stackOnly u.pf.vm hst.2.1 x hx)
        · svm_peel_step h
          obtain ⟨_, s4, hSet, hFree⟩ := (bind_ok_iff ..).mp h
          exact fun x hx => ((IdK.run (freeLegIfEmpty_oracle_idk u.pf hi) (fun hk => absurd hk (by omega)) hFree).2 x
            hx).trans ((IdK.run (settle_oracle_idk u.pf hi curSlot false) (fun _ => hSp1.mono (by omega)) hSet).2 x hx)
    exact dmp_frozen_of_oracleEq w u cert.1 (QOracle.toEq u.pf.vm fun x hx => (hQRest x hx).trans
      (QOracle.of_stackOnly u.pf.vm hClkM x hx))
end Percolator.Verify.AbstractOracleFieldDmp
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleFieldDmp."
