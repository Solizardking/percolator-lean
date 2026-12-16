import Percolator.Verify.AbstractLiqMultiExistsK

namespace Percolator.Verify.AbstractLiqMultiExistsL
open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxForward Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqForwardHelpers LeanSVM.Verify.ChainLiveness
  LeanSVM.Verify.WireAuto LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.ConstructiveChainAuto TypedLiqChainCommit
  AbstractLiqMultiExistsA AbstractLiqMultiExistsB AbstractLiqMultiExistsD AbstractLiqMultiExistsF
  AbstractLiqMultiExistsH AbstractLiqMultiExistsI AbstractLiqMultiExistsJ AbstractLiqMultiExistsK
open LeanSVM.Verify.FrameAuto (slotSize)

/-- End-to-end non-vacuity witness: concrete 2-market, 2-leg active cross-margined portfolio
(`activeLegCount = 2`, `equity = 150 < 200 = totalMm`) satisfying all `AbstractLiqMultiExistsH.MultiLegMode0Conditions`,
on which compiled `Core.TradeAndLiqOps.handleLiquidate` and `Core.dispatch` succeed, drop `activeLegCount` from `2` to
`1`, strictly reduce `totalMm` and leg 0 `rawBasis`, and preserve the healthy sibling leg on market 2 identically. -/
theorem multiLeg_two_leg_mode0_witness :
    Nonempty (AbstractLiqMultiExistsH.MultiLegMode0Conditions ACC_MEM_LO witSetup.slots.sPre) ∧
    ∃ (clk sPost : SvmState),
      let b := witSetup.slots
      Core.Kernels.getClockSlot b.sPre = .ok witSlot clk ∧
      activeLegCount clk (b.dataPtr 2) = 2 ∧
      PortfolioMarginCoherent clk (b.dataPtr 2) ∧
      portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) ∧
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      activeLegCount sPost (b.dataPtr 2) = 1 ∧
      (PortfolioHeader.read sPost (b.dataPtr 2)).totalMm.toNat <
        (PortfolioHeader.read clk (b.dataPtr 2)).totalMm.toNat ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat <
        (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
        Leg.read sPost (legPtrAt (b.dataPtr 2) j) = Leg.read clk (legPtrAt (b.dataPtr 2) j)) := by
  let S := witSetup
  let b : TxSlotBundle witChain witMetas [] liqMode0Ix witPid 8 := S.slots
  let b7 : TxSlotBundle witChain witMetas [] liqMode0Ix witPid 7 := mkCanonBundle (k := 7) S.bounds (by decide)
  have nd : ∀ j : Fin 8, b.nonDup j = true := fun j => S.nonDup j
  have nd7 : ∀ j : Fin 7, b7.nonDup j = true := fun j => by
    simp only [b7, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup witChain _ [] S.keys j.val (Nat.lt_trans j.isLt (by decide))
  have ad := slot_acct b (i := 0) (rfl : witChain.accts (b.key 0) = some witDexAcct)
  have am := slot_acct b (i := 1) (rfl : witChain.accts (b.key 1) = some witM0Acct)
  have af := slot_acct b (i := 2) (rfl : witChain.accts (b.key 2) = some witPflAcct)
  have am1 := slot_acct b (i := 7) (rfl : witChain.accts (b.key 7) = some witM1Acct)
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := ad ▸ Nat.le_of_eq witDex_size.symm
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := am ▸ Nat.le_of_eq (witMkt_size 1).symm
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := af ▸ Nat.le_of_eq witPfl_size.symm
  have ms1 : Market.size.toNat ≤ (b.acct 7).data.size := am1 ▸ Nat.le_of_eq (witMkt_size 2).symm
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := mode0_bundle_frame b7 nd7 ds ms fs
  have facts (j : Fin 8) := S.facts j.val j.isLt
  have rd : Dex.read b.sPre (b.dataPtr 0) = witDVal := ((facts 0).readStruct (svm_codec Dex) ds).trans
    ((congrArg (Dex.readBytes ∘ ChainAcct.data) ad).trans witDex_read_eq)
  have rm : Market.read b.sPre (b.dataPtr 1) = witMVal 1 := ((facts 1).readStruct (svm_codec Market) ms).trans
    ((congrArg (Market.readBytes ∘ ChainAcct.data) am).trans witM0_read_eq)
  have rh : PortfolioHeader.read b.sPre (b.dataPtr 2) = witHVal :=
    ((facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans
      ((congrArg (PortfolioHeader.readBytes ∘ ChainAcct.data) af).trans witH_read_eq)
  have rm1 : Market.read b.sPre (b.dataPtr 7) = witMVal 2 := ((facts 7).readStruct (svm_codec Market) ms1).trans
    ((congrArg (Market.readBytes ∘ ChainAcct.data) am1).trans witM1_read_eq)
  have legPre (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes witPflData j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 2) fs (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have ctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
      witDVal (witMVal 1) witHVal witL0Val :=
    let c1 := (⟨rd, rm, rh, (legPre 0 (by decide)).trans witL0_read_eq, MemStackOr.refl _ _⟩ :
      Ctx b.sPre b.sPre ..).stackOnly (pf.leg (by decide)) clockFrame
    ⟨c1.rd, c1.rm, c1.rh, c1.rl, MemStackOr.refl clk _⟩
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes witPflData j.toNat := (leg_read_of_frame pf.vp hj clockFrame).trans (legPre j hj)
  have leg1Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 1) = witL1Val := (legs 1 (by decide)).trans witL1_read_eq
  have legZ (j : UInt64) (hj : j.toNat < 8) (h2 : 2 ≤ j.toNat) : Leg.read clk (legPtrAt (b.dataPtr 2) j) = zeroLeg :=
    (legs j hj).trans (witLZ_read_eq j.toNat hj h2)
  have hSz7 : (b.acct 7).data.size = Market.size.toNat := (congrArg (fun a => a.data.size) am1).trans (witMkt_size 2)
  have mkt1Clk : Market.read clk (b.dataPtr 7) = witMVal 2 :=
    (Market.read_eq_of_memStackOr ((facts 7).dataSpan.mono (by
      change Market.size.toNat ≤ (UInt64.ofNat (b.acct 7).data.size).toNat
      rw [hSz7, show Market.size.toNat = 464 from rfl]
      decide)) clockFrame (by simp)).trans rm1
  have wr7 : ∀ j : Fin 7, j.val < 3 → metaIsWritable witMetas (b7.key j) = true := fun j hj => by
    apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b7.hLen)
    match j with
    | 0 | 1 | 2 => rfl
    | 3 | 4 | 5 | 6 => exact absurd hj (by decide)
  have key (j : Fin 8) := b.lift_read_keyPtr (i := j) (nd j)
  have wall012 : ∀ {x}, Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x →
      b.inDirtyDataSlots [0, 1, 2] x := op17Wall_sub_dirty012 b (by decide) (nd 0) (nd 1) (nd 2) pf ds ms fs
  have lift {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0))) : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clockFrame (hu.weaken fun _ hx => wall012 hx)
  have hdrI (j : Fin 8) {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) :=
    b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots (lift hu) (nd j))
  have hcoh := portfolioMarginCoherent_two ctx.rh ctx.rl leg1Eq legZ rfl rfl rfl (by decide) (by decide)
  have hbreach : portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) := by
    unfold portfolioEquityNat portfolioMmNat sumPosPnl Specs.legSum
    rw [ctx.rh, legSum_two ctx.rl leg1Eq legZ (fun L => L.posPnl.toNat)]
    decide
  have hcnt : activeLegCount clk (b.dataPtr 2) = 2 := by
    unfold activeLegCount
    rw [legSum_two ctx.rl leg1Eq legZ (fun L => if legIsOpen L then 1 else 0)]
    decide
  have hsib := twoLeg_siblingMarketAt b nd facts 7 (by decide) (by decide) (slot := witSlot) pf clockFrame wall012
    ctx.rd ctx.rh leg1Eq legZ mkt1Clk ms1 hSz7 (am1.symm ▸ rfl) rfl (by decide) (by decide) rfl rfl (by decide) rfl
    (by unfold TypedGeneralLiveness.kSideOf
        decide) (by decide) (by decide)
    (by unfold newMarginNat effNat marginAdlFloorNat
        decide)
    (by unfold newMarginNat effNat marginAdlFloorNat
        decide)
    (by unfold SyncFits effNat newMarginNat marginAdlFloorNat
        decide)
  let hCond : AbstractLiqMultiExistsH.MultiLegMode0Conditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, ix := ixSlice b
    pid := b.progIdPtr, sIn := clk, nAcc := 8, trailStart := b.slotPtr 7
    D := witDVal, M := witMVal 1, H := witHVal, L := witL0Val, i := 0, slot := witSlot
    unpack := bind_step (fwd_unpack7 b7 PErr.aliasedAccounts (by decide) (fun j _ => nd7 j)).run rfl
    num := congrArg (fun x => SvmStep.ok x b.sPre) ((b.validInput.numAccsEq).trans rfl)
    mode := congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
    qty := congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
    checks := mode0_bundle_checks b7 nd7 wr7 rfl rfl rfl ⟨rfl, rfl, rfl⟩ ⟨witDex_size, witMkt_size 1, witPfl_size⟩
      ⟨witDex_read_eq.symm ▸ rfl, witM0_read_eq.symm ▸ rfl, witH_read_eq.symm ▸ rfl⟩
    marketDex := (Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex rm).trans ((by decide : (witMVal 1).dex = witDexKey).trans (key 0).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex rh).trans ((by decide : witHVal.dex = witDexKey).trans (key 0).symm), rfl⟩
    vaultMint := mode0_bundle_vault b7 nd7 rd rfl rfl rfl
      (by decide : (b7.acct 4).owner = b7.key 6) (by decide : (b7.acct 5).owner = b7.key 6)
    distinct := (requireKeyNe_ok_iff ..).mpr
      ⟨fun eq => b.key_ne (by decide : (3 : Fin 8) ≠ 5) (nd 3) (nd 5) ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
    statusRead := market_get_status_of_read rm, clock := clock
    oracle := bind_step (fieldRun Market.lastOracleSlot ctx.rm)
      (bind_step (fieldRun Market.maxStaleness ctx.rm) (guard (by decide)))
    scan := find_leg_from_slots (by decide : (0 : UInt64).toNat < 8) legs (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (by simp only [show (0 : UInt64).toNat = 0 from rfl, witL0_read_eq]
          decide)
    marketKey := (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market ctx.rl).trans ((by decide : witL0Val.market = witM0Key).trans
        ((hdrI 1 (MemStackOr.refl clk _)).1).symm), rfl⟩
    frame := pf, idx := by decide, reads := ctx, room := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
    trailRun := fun u hu => by
      have above6 : STACK_MEM_HI.toNat ≤ (b.slotPtr 6).toNat := (facts 6).above
      have fits6 : (b.slotPtr 6).toNat + 88 + (b.acct 6).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (facts 6).fits
      have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hData : ABI.accDataOffset.toNat = 88 := rfl
      exact nextCursor_congr ((clockFrame.weaken fun _ hf => hf.elim).trans_same hu) above6 (by omega)
        (fun _ hx hwl => bundle_dirty_disj_slotField b (nd 6) (off := 0) (w := 88) (by decide)
          (by rwa [u64_add_0]) (wall012 hwl))
        ((nextCursor_chain_ok b).1 6 (by decide))
    pubkeys := fun u hu => ⟨((hdrI 1 hu).2.1).trans (bundle_progId_stable b (lift hu) (nd 0)).symm,
      (hdrI 1 hu).2.2.1.trans (((congrArg (fun a => a.data.size) am).trans (witMkt_size 1)) ▸ rfl), (hdrI 1 hu).1⟩
    nonzero := fun e => absurd (e ▸ (facts 1).above : STACK_MEM_HI.toNat ≤ (0 : UInt64).toNat) (by decide)
    mktHdr := fun _ hx hwl => by
      rcases hx with h | h | h | h
      iterate 3 exact bundle_dirty_disj_slotField b (nd 1) (by decide) h (wall012 hwl)
      exact bundle_dirty_disj_progId b (nd 0) h (wall012 hwl)
    mktHdrValid := ⟨slotHdrSpan b facts 1 (by decide), slotHdrSpan b facts 1 (by decide),
      slotHdrSpan b facts 1 (by decide), ⟨by have := b.disj_progId (nd 0)
                                             have := (b.disj_stack (nd 0)).1
                                             omega, (b.disj_progId (nd 0)).2⟩⟩
    activeMarket := rfl, magic := rfl, fresh := by decide, activeLeg := by decide, openLeg := Or.inl rfl
    risk := by decide, liveOi := by decide, coherent := hcoh, equityBreach := hbreach
    sibCovered := fun j hj hne => by
      change (fun L : Leg => L.cachedMm.toNat ≤ L.lockedMm.toNat + L.posPnl.toNat)
        (Leg.read clk (legPtrAt (b.dataPtr 2) j))
      rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [leg1Eq]
        decide
      all_goals
        rw [legZ _ (by decide) (by decide)]
        decide
    loss := by unfold TypedGeneralLiveness.kSideOf
               decide
    lossCoversMm := by unfold legLossNat TypedGeneralLiveness.kSideOf
                       decide
    fits := by unfold SyncFits effNat newMarginNat marginAdlFloorNat
               decide
    totPnl := by decide, capDex := by decide, bufDex := by decide, insMktFit := by decide
    insDexFit := by decide, realMktFit := by decide, resDexFit := by decide, feeLe := by decide
    rawFits := by decide, balOi := rfl, oiLongLe := by decide, oiShortLe := by decide
    count := by decide, mm := by decide, im := by decide, siblings := hsib
    parse := parseIxOnly_ok b, ixLen := S.ixLen.symm ▸ by decide
    opcode := by
      have hb0 := readIxByte b 0 (by decide)
      rwa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hb0 }
  obtain ⟨sPost, hHandler, hDisp, hPost⟩ := AbstractLiqMultiExistsI.multiLeg_mode0_constructive hCond
  exact ⟨⟨hCond⟩, clk, sPost, clock, hcnt, hcoh, hbreach, hHandler, hDisp, Nat.succ.inj (hPost.2.2.1.trans hcnt),
    ctx.rh ▸ hPost.2.2.2.2.2.2.1, ctx.rl ▸ hPost.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2⟩

end Percolator.Verify.AbstractLiqMultiExistsL

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsL."
